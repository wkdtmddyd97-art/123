# -*- coding: utf-8 -*-
"""
REMS LOCAL - UI (PySide6 + pyqtgraph)

✅ 반영
- MAIN/DATA: 사용자가 제공한 2026-01-27 버전 구성으로 복구(레이아웃/구성/그래프/전압·전류표 분리)
- SEARCH/ALARM/REPORT/SETUP: 기존(최근 안정화 버전) 유지
  - 창모드↔전체화면 전환 시 표가 점점 커지는 현상 방지(가로폭 기준 스케일 + 디바운스 + 누적폭 방지)
  - 테이블 값 중앙정렬, 선택 시 텍스트 굵게
  - SEARCH: 상단 20줄 표시, 하단 요약/총누적 카드 스크롤 없이 표시
  - REPORT: 우측 여백에 막대그래프(시간별/일별/월별), 시간별은 05~21만 표출
"""

from __future__ import annotations

import json
import csv
import os
import random
import sqlite3
import sys
import unicodedata
import math
import calendar
from datetime import date, datetime, timedelta
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from html import escape as html_escape

from PySide6.QtCore import Qt, QTimer, QDate, QRect
from PySide6.QtGui import (
    QFont, QPainter, QColor, QLinearGradient, QRadialGradient, QPen, QFontMetrics, QPixmap
)
from PySide6.QtWidgets import (
    QApplication,
    QAbstractItemView,
    QComboBox,
    QDateEdit,
    QDialog,
    QFrame,
    QGridLayout,
    QHBoxLayout,
    QLabel,
    QLineEdit,
    QMainWindow,
    QMessageBox,
    QPushButton,
    QSizePolicy,
    QSpinBox,
    QTabWidget,
    QTableWidget,
    QTableWidgetItem,
    QVBoxLayout,
    QWidget,
    QHeaderView,
    QStyledItemDelegate,
    QStyleOptionViewItem,
    QStyle,
    QFileDialog,
)

import pyqtgraph as pg


APP_TITLE = "REMS LOCAL"
APP_DIR = os.path.dirname(sys.executable) if getattr(sys, "frozen", False) else os.path.dirname(os.path.abspath(__file__))

BENIGN_FAULTS = set()  # PV UNDER VOLTAGE


# ------------------------- utils -------------------------
def p_app(path: str) -> str:
    if not path:
        return ""
    return path if os.path.isabs(path) else os.path.join(APP_DIR, path)


def msg_err(parent: QWidget, title: str, text: str):
    QMessageBox.critical(parent, title, text)


def display_len(s: str) -> int:
    n = 0
    for ch in s:
        if unicodedata.east_asian_width(ch) in ("W", "F"):
            n += 2
        else:
            n += 1
    return n


def trim_ts_minute(ts: str) -> str:
    if not ts:
        return ""
    ts = str(ts)
    return ts[:16] if len(ts) >= 16 else ts


def safe_float(x: Any) -> Optional[float]:
    try:
        if x is None:
            return None
        v = float(x)
        if v != v:
            return None
        return v
    except Exception:
        return None


def safe_int(x: Any) -> Optional[int]:
    try:
        if x is None:
            return None
        return int(float(x))
    except Exception:
        return None


def pick_first(row, keys):
    """Return first non-None numeric value from row for the given candidate keys.

    - row: sqlite3.Row, dict, or any Mapping-like.
    - keys: list of possible column names.

    This helper is case-insensitive on column names.
    """
    if row is None:
        return None

    # Normalize to a dict-like mapping
    try:
        if hasattr(row, 'keys') and not isinstance(row, dict):
            mapping = {str(k): row[k] for k in row.keys()}
        else:
            mapping = dict(row)
    except Exception:
        try:
            mapping = dict(row)
        except Exception:
            return None

    lower = {k.lower(): v for k, v in mapping.items()}

    for k in keys:
        if k is None:
            continue
        ks = str(k)
        if ks in mapping:
            v = safe_float(mapping.get(ks))
            if v is not None:
                return v
        lk = ks.lower()
        if lk in lower:
            v = safe_float(lower.get(lk))
            if v is not None:
                return v
    return None

def fault_label(code: int) -> str:
    if code == 48:
        return "PV저전압"
    return str(code)


def load_cfg() -> Dict[str, Any]:
    cfg_path = os.path.join(APP_DIR, "config.json")
    if not os.path.exists(cfg_path):
        raise FileNotFoundError(f"config.json not found: {cfg_path}")
    with open(cfg_path, "r", encoding="utf-8-sig") as f:
        cfg = json.load(f)

    cfg.setdefault("site_name", "REMS LOCAL")
    cfg.setdefault("logo_path", "")
    cfg.setdefault("db_path", "rems_local.sqlite")

    cfg.setdefault("capacity_kw", cfg.get("plant_capacity_kw", 3.7))
    cfg.setdefault("co2_kg_per_kwh", 0.466)
    cfg.setdefault("energy_scale", 1.0)

    if "inverter_ids" not in cfg:
        inv_raw = cfg.get("inverter_id", 1)
        try:
            inv = int(str(inv_raw).strip())
        except Exception:
            inv = 1
        cfg["inverter_ids"] = [inv]

    if (
        "inverter_names" not in cfg
        or not isinstance(cfg["inverter_names"], list)
        or len(cfg["inverter_names"]) != len(cfg["inverter_ids"])
    ):
        cfg["inverter_names"] = [f"인버터{i+1}" for i in range(len(cfg["inverter_ids"]))]

    cfg.setdefault("ui_refresh_ms", 1000)

    # setup 저장영역(없으면 기본)
    cfg.setdefault("setup_inverters", [])
    cfg.setdefault("setup_sensors", {
        "tilt_id": 1,
        "hori_id": 2,
        "maker": "MRT",
        "port": "COM1",
        "saved_at": "",
    })
    cfg.setdefault("setup_basic", {
        "site_name": cfg.get("site_name", "REMS LOCAL"),
        "capacity_kw": float(cfg.get("capacity_kw", 3.7) or 3.7),
        "expected_kw": float(cfg.get("expected_kw", cfg.get("capacity_kw", 3.7)) or 3.7),
        "module_rated_w": int(cfg.get("module_rated_w", 550) or 550),
        "install_date": cfg.get("install_date", ""),
        "diagnosis_min": int(cfg.get("diagnosis_min", 10) or 10),
        "logo_path": cfg.get("logo_path", ""),
        "saved_at": "",
    })
    return cfg


def save_cfg(cfg: Dict[str, Any]):
    cfg_path = os.path.join(APP_DIR, "config.json")
    with open(cfg_path, "w", encoding="utf-8-sig") as f:
        json.dump(cfg, f, ensure_ascii=False, indent=2)


def _to_sqlite_ro_uri(db_path: str) -> str:
    u = db_path.replace("\\", "/")
    if u.startswith("file:"):
        return u
    return f"file:{u}?mode=ro"


def connect_db_ro(db_path: str) -> sqlite3.Connection:
    try:
        con = sqlite3.connect(_to_sqlite_ro_uri(db_path), uri=True, check_same_thread=False)
    except Exception:
        con = sqlite3.connect(db_path, check_same_thread=False)
    con.row_factory = sqlite3.Row
    try:
        con.execute("PRAGMA busy_timeout=30000;")
    except Exception:
        pass
    return con


# ------------------------- DB Queries -------------------------
def fetch_samples_10min(
    con: sqlite3.Connection,
    inv_ids: List[int],
    ts_from: str,
    ts_to: str,
    extra_where: str = "",
    extra_params: Tuple[Any, ...] = (),
    limit: int = 20000,
) -> List[sqlite3.Row]:
    if not inv_ids:
        return []
    placeholders = ",".join(["?"] * len(inv_ids))
    sql = f"""
    SELECT s.*
    FROM samples s
    JOIN (
        SELECT inv_id, MAX(ts) AS ts
        FROM samples
        WHERE inv_id IN ({placeholders})
          AND ts >= ?
          AND ts <= ?
          {extra_where}
        GROUP BY inv_id, CAST(strftime('%s', ts) / 600 AS INTEGER)
    ) t
    ON s.inv_id = t.inv_id AND s.ts = t.ts
    ORDER BY s.ts ASC, s.inv_id ASC
    LIMIT {int(limit)}
    """
    params: Tuple[Any, ...] = (*inv_ids, ts_from, ts_to, *extra_params)
    return con.execute(sql, params).fetchall()


def calc_summary_numeric(
    rows: List[List[Any]],
    col_indexes: List[int],
    allow_sum: List[bool],
    digits: List[int],
) -> Dict[str, List[str]]:
    nums: List[List[float]] = [[] for _ in col_indexes]
    for r in rows:
        for i, c in enumerate(col_indexes):
            try:
                nums[i].append(float(r[c]))
            except Exception:
                pass

    def f_or_dash(x: Optional[float], d: int) -> str:
        if x is None:
            return "-"
        return f"{x:.{d}f}"

    max_row, min_row, sum_row, avg_row = [], [], [], []
    for i, arr in enumerate(nums):
        d = digits[i] if i < len(digits) else 1
        if not arr:
            max_row.append("-")
            min_row.append("-")
            sum_row.append("-")
            avg_row.append("-")
            continue
        mx = max(arr)
        mn = min(arr)
        av = sum(arr) / len(arr)
        max_row.append(f_or_dash(mx, d))
        min_row.append(f_or_dash(mn, d))
        avg_row.append(f_or_dash(av, d))
        sum_row.append(f_or_dash(sum(arr), d) if allow_sum[i] else "-")

    return {"최대값": max_row, "최소값": min_row, "합계": sum_row, "평균": avg_row}


# ------------------------- Background -------------------------
class StarBackgroundWidget(QWidget):
    def __init__(self):
        super().__init__()
        self._stars: List[Tuple[float, float, float, int, QColor]] = []
        self._last_size: Tuple[int, int] = (0, 0)
        self._seed = 202601

    def _regen(self):
        w, h = self.width(), self.height()
        if w <= 10 or h <= 10:
            return
        if (w, h) == self._last_size:
            return
        self._last_size = (w, h)

        rnd = random.Random(self._seed + w * 7 + h * 13)
        count = max(220, int((w * h) / 5500))
        self._stars.clear()

        for _ in range(count):
            x = rnd.random() * w
            y = rnd.random() * h
            r = rnd.random() * 1.6 + 0.3
            alpha = rnd.randint(85, 220)
            tint = rnd.random()
            if tint < 0.15:
                col = QColor(150, 200, 255, alpha)
            elif tint < 0.25:
                col = QColor(255, 220, 160, alpha)
            else:
                col = QColor(240, 245, 255, alpha)
            self._stars.append((x, y, r, alpha, col))

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self._regen()
        self.update()

    def paintEvent(self, event):
        self._regen()
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing, True)

        g = QLinearGradient(0, 0, 0, self.height())
        g.setColorAt(0.0, QColor(6, 10, 26))
        g.setColorAt(0.5, QColor(10, 18, 40))
        g.setColorAt(1.0, QColor(4, 8, 18))
        p.fillRect(self.rect(), g)

        w, h = self.width(), self.height()

        def nebula(cx, cy, radius, color: QColor):
            rg = QRadialGradient(cx, cy, radius)
            c0 = QColor(color.red(), color.green(), color.blue(), 62)
            c1 = QColor(color.red(), color.green(), color.blue(), 0)
            rg.setColorAt(0.0, c0)
            rg.setColorAt(1.0, c1)
            p.setBrush(rg)
            p.setPen(Qt.NoPen)
            p.drawEllipse(int(cx - radius), int(cy - radius), int(radius * 2), int(radius * 2))

        nebula(w * 0.25, h * 0.35, min(w, h) * 0.45, QColor(80, 120, 255))
        nebula(w * 0.78, h * 0.55, min(w, h) * 0.55, QColor(210, 120, 255))
        nebula(w * 0.55, h * 0.25, min(w, h) * 0.35, QColor(120, 210, 255))

        p.setPen(Qt.NoPen)
        for x, y, r, _, col in self._stars:
            p.setBrush(col)
            p.drawEllipse(int(x), int(y), int(max(1.0, r)), int(max(1.0, r)))
        p.end()


# ------------------------- Glass Table Delegate -------------------------
class GlassItemDelegate(QStyledItemDelegate):
    def __init__(self, parent=None, warm: QColor = None, cool: QColor = None):
        super().__init__(parent)
        self.cool = cool or QColor(170, 235, 255, 40)
        self.warm = warm or QColor(255, 220, 170, 40)
        self.text_main = QColor(248, 250, 252)
        self.text_meta = QColor(226, 232, 240)
        self.text_time = QColor(224, 242, 254)

    def paint(self, painter: QPainter, option: QStyleOptionViewItem, index):
        painter.save()
        r = option.rect
        base = self.cool if (index.row() % 2 == 0) else self.warm

        grad = QLinearGradient(r.topLeft(), r.bottomLeft())
        top = QColor(base.red(), base.green(), base.blue(), min(78, base.alpha() + 28))
        mid = QColor(base.red(), base.green(), base.blue(), base.alpha())
        bot = QColor(max(0, base.red() - 18), max(0, base.green() - 18), max(0, base.blue() - 18), max(26, base.alpha() - 10))
        grad.setColorAt(0.00, top)
        grad.setColorAt(0.55, mid)
        grad.setColorAt(1.00, bot)

        painter.setPen(Qt.NoPen)
        painter.setBrush(grad)
        painter.drawRect(r)

        painter.setPen(QPen(QColor(255, 255, 255, 50), 1))
        painter.drawLine(r.left(), r.top(), r.right(), r.top())
        painter.setPen(QPen(QColor(0, 0, 0, 24), 1))
        painter.drawLine(r.left(), r.bottom(), r.right(), r.bottom())

        selected = bool(option.state & QStyle.State_Selected)
        if selected:
            painter.setBrush(QColor(255, 255, 255, 22))
            painter.setPen(Qt.NoPen)
            painter.drawRect(r)
            painter.setPen(QPen(QColor(255, 255, 255, 70), 1))
            painter.setBrush(Qt.NoBrush)
            painter.drawRect(r.adjusted(1, 1, -1, -1))

        col = index.column()
        if col == 0:
            pen = self.text_meta
        elif col == 1:
            pen = self.text_time
        else:
            pen = self.text_main
        painter.setPen(pen)

        txt = str(index.data() or "")
        rr = QRect(r.left() + 6, r.top() + 2, r.width() - 12, r.height() - 4)

        f = QFont(option.font)
        if selected:
            f.setBold(True)
        painter.setFont(f)
        painter.drawText(rr, Qt.AlignCenter | Qt.AlignVCenter, txt)
        painter.restore()



# ------------------------- Click-to-popup DateEdit -------------------------
class ClickPopupDateEdit(QDateEdit):
    """QDateEdit: 날짜 셀(텍스트)을 눌러도 달력 팝업이 뜨도록."""
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.setCalendarPopup(True)

    def mousePressEvent(self, event):
        super().mousePressEvent(event)
        try:
            if event.button() == Qt.LeftButton:
                self.showPopup()
        except Exception:
            pass


class SmartReportDateEdit(ClickPopupDateEdit):
    """REPORT 탭용 날짜 입력.
    - picker_mode='date': 일반 달력 (yyyy-MM-dd)
    - picker_mode='month': 연/월만 선택 (yyyy-MM) -> 내부 date는 해당월 1일
    - picker_mode='year': 연도만 선택 (yyyy) -> 내부 date는 해당년 1월 1일
    """
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self._picker_mode = "date"
        self._year_min = 2000
        self._year_max = 2100

    def set_picker_mode(self, mode: str):
        mode = (mode or "date").lower()
        if mode not in ("date", "month", "year"):
            mode = "date"
        self._picker_mode = mode
        self.setCalendarPopup(mode == "date")

    def showPopup(self):
        if getattr(self, "_picker_mode", "date") == "date":
            return super().showPopup()
        try:
            if self._picker_mode == "month":
                self._show_month_dialog()
            elif self._picker_mode == "year":
                self._show_year_dialog()
        except Exception:
            # fallback
            try:
                self.setCalendarPopup(True)
                super().showPopup()
            except Exception:
                pass

    def _show_month_dialog(self):
        d = self.date()
        dlg = QDialog(self)
        dlg.setWindowTitle("월 선택")
        dlg.setModal(True)

        lay = QVBoxLayout(dlg)
        row = QHBoxLayout()
        lay.addLayout(row)

        sp_year = QSpinBox(dlg)
        sp_year.setRange(self._year_min, self._year_max)
        sp_year.setValue(d.year())
        sp_year.setSuffix("년")

        cb_month = QComboBox(dlg)
        for m in range(1, 13):
            cb_month.addItem(f"{m}월", m)
        cb_month.setCurrentIndex(max(0, min(11, d.month() - 1)))

        row.addWidget(sp_year)
        row.addWidget(cb_month)

        btns = QHBoxLayout()
        lay.addLayout(btns)
        btn_ok = QPushButton("확인", dlg)
        btn_cancel = QPushButton("취소", dlg)
        btns.addStretch(1)
        btns.addWidget(btn_ok)
        btns.addWidget(btn_cancel)

        btn_ok.clicked.connect(dlg.accept)
        btn_cancel.clicked.connect(dlg.reject)

        if dlg.exec() == QDialog.Accepted:
            y = sp_year.value()
            m = int(cb_month.currentData())
            self.setDate(QDate(y, m, 1))

    def _show_year_dialog(self):
        d = self.date()
        dlg = QDialog(self)
        dlg.setWindowTitle("연도 선택")
        dlg.setModal(True)

        lay = QVBoxLayout(dlg)
        sp_year = QSpinBox(dlg)
        sp_year.setRange(self._year_min, self._year_max)
        sp_year.setValue(d.year())
        sp_year.setSuffix("년")
        lay.addWidget(sp_year)

        btns = QHBoxLayout()
        lay.addLayout(btns)
        btn_ok = QPushButton("확인", dlg)
        btn_cancel = QPushButton("취소", dlg)
        btns.addStretch(1)
        btns.addWidget(btn_ok)
        btns.addWidget(btn_cancel)

        btn_ok.clicked.connect(dlg.accept)
        btn_cancel.clicked.connect(dlg.reject)

        if dlg.exec() == QDialog.Accepted:
            y = sp_year.value()
            self.setDate(QDate(y, 1, 1))

# ------------------------- UI Components -------------------------
class InfoCell(QFrame):
    def __init__(self, title: str, value: str = "-", big: bool = False, name: str = "card"):
        super().__init__()
        self.setObjectName(name)
        self._base_title = 12
        self._base_value = 24 if big else 16

        lay = QVBoxLayout(self)
        lay.setContentsMargins(14, 12, 14, 12)
        lay.setSpacing(8)

        self.lbl_title = QLabel(title)
        self.lbl_title.setObjectName("cellTitle")
        self.lbl_title.setAlignment(Qt.AlignCenter | Qt.AlignVCenter)

        self.sep = QFrame()
        self.sep.setFrameShape(QFrame.HLine)
        self.sep.setObjectName("cellSep")

        self.lbl_value = QLabel(value)
        self.lbl_value.setObjectName("cellValue")
        self.lbl_value.setAlignment(Qt.AlignCenter | Qt.AlignVCenter)

        lay.addWidget(self.lbl_title)
        lay.addWidget(self.sep)
        lay.addWidget(self.lbl_value, 1)

        self.apply_scale(1.0)

    def set_value(self, text: str):
        self.lbl_value.setText(text)

    def apply_scale(self, s: float):
        t = QFont(self.lbl_title.font())
        t.setPointSize(max(10, int(self._base_title * s)))
        t.setBold(True)
        self.lbl_title.setFont(t)

        v = QFont(self.lbl_value.font())
        v.setPointSize(max(12, int(self._base_value * s)))
        v.setBold(True)
        self.lbl_value.setFont(v)


# ------------------------- (1/27) MAIN/DATA widgets -------------------------
class Cell(QFrame):
    """1/27 버전: 제목/값 카드"""
    def __init__(self, title: str, value: str = "-", value_size: int = 18):
        super().__init__()
        self.setObjectName("cell27")
        lay = QVBoxLayout(self)
        lay.setContentsMargins(12, 10, 12, 10)
        lay.setSpacing(6)

        self.lbl_title = QLabel(title)
        self.lbl_title.setObjectName("cell27Title")
        self.lbl_title.setAlignment(Qt.AlignCenter)

        self.sep = QFrame()
        self.sep.setObjectName("cell27Sep")
        self.sep.setFixedHeight(2)

        self.lbl_val = QLabel(value)
        self.lbl_val.setObjectName("cell27Value")
        self.lbl_val.setAlignment(Qt.AlignCenter)

        f = self.lbl_val.font()
        f.setPointSize(value_size)
        f.setBold(True)
        self.lbl_val.setFont(f)

        lay.addWidget(self.lbl_title)
        lay.addWidget(self.sep)
        lay.addWidget(self.lbl_val, 1)

    def set_value(self, text: str):
        self.lbl_val.setText(text)


class StatusCell(Cell):
    """1/27 버전: 상태 표시"""
    def __init__(self):
        super().__init__("상태", "-", value_size=18)
        self.set_status("-", None)

    def set_status(self, state: str, err: Optional[str] = None):
        s = (state or "-").strip()

        if s in ("고장", "FAULT", "ERR"):
            color = "#ef4444"
        elif s in ("통신불가", "통신끊김", "COMM", "NO COMM", "NO_RESPONSE"):
            color = "#f97316"
        elif s in ("작동", "작동", "RUN"):
            color = "#22c55e"
        elif s in ("정지", "대기", "STOP", "IDLE"):
            color = "#94a3b8"
        else:
            color = "#e5e7eb"

        self.lbl_val.setText(s if s else "-")
        self.lbl_val.setStyleSheet(f"color:{color}; font-weight:900;")

        tip = str(err) if err else ""
        self.lbl_title.setToolTip(tip)
        self.lbl_val.setToolTip(tip)

class GlassMini2x3(QFrame):
    """
    DATA 탭 전압/전류용 2행 3열 "유리(Glass)" 표
    - 0행: L1 L2 L3
    - 1행: 값
    - SEARCH 탭과 동일한 GlassItemDelegate로 셀을 유리처럼 렌더링
    """
    def __init__(self, title: str):
        super().__init__()
        self.setObjectName("glassMiniBox")
        self._base_pt = 12

        v = QVBoxLayout(self)
        v.setContentsMargins(0, 0, 0, 0)
        v.setSpacing(8)

        self.lbl = QLabel(title)
        self.lbl.setObjectName("glassMiniTitle")
        self.lbl.setAlignment(Qt.AlignCenter | Qt.AlignVCenter)
        v.addWidget(self.lbl)

        self.tbl = QTableWidget(2, 3)
        self.tbl.setObjectName("glassMiniTable")
        self.tbl.setEditTriggers(QAbstractItemView.NoEditTriggers)
        self.tbl.setSelectionMode(QAbstractItemView.NoSelection)
        self.tbl.setFocusPolicy(Qt.NoFocus)
        self.tbl.setSortingEnabled(False)
        self.tbl.setWordWrap(False)
        self.tbl.verticalHeader().setVisible(False)
        self.tbl.horizontalHeader().setVisible(False)
        self.tbl.setShowGrid(True)
        self.tbl.setAlternatingRowColors(False)
        self.tbl.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.tbl.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.tbl.setItemDelegate(GlassItemDelegate(self.tbl))
        self.tbl.horizontalHeader().setSectionResizeMode(QHeaderView.Stretch)
        self.tbl.verticalHeader().setSectionResizeMode(QHeaderView.Fixed)

        # 헤더/값 초기화
        heads = ["L1", "L2", "L3"]
        for c, t in enumerate(heads):
            it = QTableWidgetItem(t)
            it.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
            f = QFont()
            f.setBold(True)
            pt = (QApplication.font().pointSize() if QApplication.instance() else self._base_pt)
            f.setPointSize(max(9, int(pt)))
            it.setFont(f)
            self.tbl.setItem(0, c, it)

        for c in range(3):
            it = QTableWidgetItem("0.0")
            it.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
            f = QFont()
            f.setBold(True)
            pt = (QApplication.font().pointSize() if QApplication.instance() else self._base_pt)
            f.setPointSize(max(9, int(pt)))
            it.setFont(f)
            self.tbl.setItem(1, c, it)

        v.addWidget(self.tbl, 1)

    def set_values(self, a: float, b: float, c: float, fmt: str = "{:.1f}"):
        vals = [a, b, c]
        for i in range(3):
            it = self.tbl.item(1, i)
            if it is None:
                it = QTableWidgetItem()
                it.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
                self.tbl.setItem(1, i, it)

            v = vals[i]
            if v is None:
                it.setText("-")
                continue

            try:
                it.setText(fmt.format(float(v)))
            except Exception:
                it.setText(str(v))

    def apply_scale(self, s: float, total_h: Optional[int] = None):
        """SEARCH 탭 상단표 값 폰트와 동일하게 맞춤 (글자크기 포함)"""
        pt = QApplication.font().pointSize() if QApplication.instance() else self._base_pt
        pt = max(9, int(pt))
        pt_big = max(9, int(pt * 1.20))

        # 타이틀
        ft = QFont(self.lbl.font())
        ft.setBold(True)
        ft.setPointSize(pt_big)
        self.lbl.setFont(ft)

        # 헤더/값: 굵게 + 20% 확대
        f = QFont()
        f.setBold(True)
        f.setPointSize(pt_big)

        for c in range(3):
            it0 = self.tbl.item(0, c)
            if it0:
                it0.setFont(f)
                it0.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
            it1 = self.tbl.item(1, c)
            if it1:
                it1.setFont(f)
                it1.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)

        # 높이/행높이는 건드리지 않음
        self.tbl.viewport().update()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self._reflow_rows()

    def _reflow_rows(self):
        """유리표의 2행(헤더/값)이 위젯 높이에 맞춰 커지도록 재배치"""
        lay = self.layout()
        if lay is None:
            return

        m = lay.contentsMargins()
        spacing = lay.spacing()
        title_h = self.lbl.sizeHint().height()
        total = self.height()

        # 테이블 영역에 줄 수 있는 높이
        avail = total - m.top() - m.bottom() - title_h - spacing
        avail = max(avail, 120)

        header_h = self.tbl.horizontalHeader().height()
        frame = self.tbl.frameWidth() * 2
        body = max(80, avail - header_h - frame)

        # 위(헤더) / 아래(값) : 동일 높이(1:1)
        h0 = max(44, int(body * 0.50))
        h1 = max(44, body - h0)

        self.tbl.setRowHeight(0, h0)
        self.tbl.setRowHeight(1, h1)

        # 테이블 자체 높이를 꽉 채움(스크롤 없이)
        self.tbl.setFixedHeight(int(header_h + frame + h0 + h1))

        # 폰트: 표/행/셀 크기는 유지하고, 가독성을 위해 폰트만 확대
        pt = QApplication.font().pointSize() if QApplication.instance() else self._base_pt
        pt = max(9, int(pt))

        head_pt = max(10, int(pt * 2.0))
        val_pt = max(10, int(pt * 2.0))

        f_head = QFont()
        f_head.setBold(True)
        f_head.setPointSize(head_pt)

        f_val = QFont()
        f_val.setBold(True)
        f_val.setPointSize(val_pt)

        for c in range(3):
            it_h = self.tbl.item(0, c)
            if it_h:
                it_h.setFont(f_head)
                it_h.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
            it_v = self.tbl.item(1, c)
            if it_v:
                it_v.setFont(f_val)
                it_v.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)

        f_title = QFont(self.lbl.font())
        f_title.setBold(True)
        f_title.setPointSize(max(9, pt))
        self.lbl.setFont(f_title)

class BarChart(pg.PlotWidget):
    """막대그래프"""
    def __init__(self, title: str, y_label: str):
        super().__init__()
        self.setBackground(None)
        self.showGrid(x=False, y=True, alpha=0.2)
        self.setMenuEnabled(False)
        self.setMouseEnabled(x=False, y=False)
        self.getPlotItem().setTitle(title, color="#e5e7eb", size="11pt")
        self.getAxis("left").setTextPen(pg.mkPen("#cbd5e1"))
        self.getAxis("bottom").setTextPen(pg.mkPen("#cbd5e1"))
        self.getAxis("left").setLabel(y_label, color="#cbd5e1")

    def update_bars(self, names: List[str], values: List[float], colors: Optional[List[str]] = None):
        self.clear()
        if not names:
            names = ["-"]
        if not values:
            values = [0.0]
        if colors is None or len(colors) != len(values):
            colors = ["#38bdf8"] * len(values)

        n = len(values)
        width = max(0.18, min(0.65, 0.75 - 0.02 * max(0, n - 1)))
        y = [max(0.0, float(v)) for v in values]
        ymax = max(y) if y else 0.0
        self.setYRange(0, max(1.0, ymax * 1.25))

        for i, v in enumerate(y):
            bar = pg.BarGraphItem(x=[i], height=[v], width=width, brush=pg.mkBrush(colors[i]), pen=pg.mkPen("#334155"))
            self.addItem(bar)
            t = pg.TextItem(text=f"{v:.1f}", anchor=(0.5, 1.3), color="#e5e7eb")
            t.setPos(i, v)
            self.addItem(t)

        ticks = [(i, names[i]) for i in range(len(names))]
        self.getAxis("bottom").setTicks([ticks])


class HBarChart(pg.PlotWidget):
    """REPORT 우측 가로 막대그래프"""
    def __init__(self, title: str, x_label: str):
        super().__init__()
        self.setBackground(None)
        self.showGrid(x=True, y=False, alpha=0.2)
        self.setMenuEnabled(False)
        self.setMouseEnabled(x=False, y=False)
        self.getPlotItem().setTitle(title, color="#e5e7eb", size="11pt")
        self.getAxis("bottom").setTextPen(pg.mkPen("#cbd5e1"))
        self.getAxis("left").setTextPen(pg.mkPen("#cbd5e1"))
        self.getAxis("bottom").setLabel(x_label, color="#cbd5e1")

    def update_hbars(self, labels: List[str], values: List[float]):
        self.clear()
        if not labels:
            labels = ["-"]
        if not values:
            values = [0.0]

        y_pos = list(range(len(values)))
        vmax = max(values) if values else 0.0
        self.setXRange(0, max(1.0, vmax * 1.25))
        self.setYRange(-1, len(values))

        # y축 tick
        ticks = [(i, labels[i]) for i in range(len(labels))]
        self.getAxis("left").setTicks([ticks])

        for i, v in enumerate(values):
            v = max(0.0, float(v))
            bar = pg.BarGraphItem(x0=0, y=[i], width=[v], height=0.6, brush=pg.mkBrush("#38bdf8"), pen=pg.mkPen("#334155"))
            self.addItem(bar)
            t = pg.TextItem(text=f"{v:.1f}", anchor=(0, 0.5), color="#e5e7eb")
            t.setPos(v, i)
            self.addItem(t)


# ------------------------- MainWindow -------------------------
class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle(APP_TITLE)

        pg.setConfigOption("foreground", "#e5e7eb")
        pg.setConfigOption("antialias", True)

        self.cfg = load_cfg()
        self.scale_energy = float(self.cfg.get("energy_scale", 1.0) or 1.0)
        self.db_path = p_app(self.cfg.get("db_path", "rems_local.sqlite"))
        self.inv_ids: List[int] = [int(x) for x in self.cfg.get("inverter_ids", [1])]
        self.inv_names: List[str] = list(self.cfg.get("inverter_names", ["인버터1"]))
        # ✅ ID → 이름 매핑 (UI 표시/테이블용)
        if len(self.inv_names) != len(self.inv_ids):
            self.inv_names = [
                self.inv_names[i] if i < len(self.inv_names) else f"인버터{i+1}"
                for i in range(len(self.inv_ids))
            ]
        self.inv_names_map = dict(zip(self.inv_ids, self.inv_names))
        self.refresh_ms = int(self.cfg.get("ui_refresh_ms", 1000) or 1000)
        # Alarm thresholds (optional in config)
        self.alarm_pv_low_v = safe_float(self.cfg.get("alarm_pv_low_v")) or 150.0
        self.alarm_ac_low_v = safe_float(self.cfg.get("alarm_ac_low_v")) or 180.0


        # (기존 안정화) 가로 기준 스케일
        self._ref_w = 1400
        self._scale = 1.0
        self._base_app_font_pt = QApplication.font().pointSize() if QApplication.font().pointSize() > 0 else 10

        self._search_layout_pending = False
        self._alarm_layout_pending = False
        self._report_layout_pending = False

        self._search_layout_key = None
        self._alarm_layout_key = None
        self._report_layout_key = None

        # ✅ resize 디바운스(전체화면 전환시 단계적 커짐 방지)
        self._resize_debounce = QTimer(self)
        self._resize_debounce.setSingleShot(True)
        self._resize_debounce.setInterval(120)
        self._resize_debounce.timeout.connect(self.apply_scale_by_window)

        self._build_ui()

        # MAIN 자동 갱신
        self.timer_main = QTimer(self)
        self.timer_main.timeout.connect(self.refresh_main_data)
        self.timer_main.start(self.refresh_ms)
        QTimer.singleShot(0, self._post_init)

    def _post_init(self):
        try:
            self.on_search_query()
        except Exception:
            pass
        try:
            self.on_alarm_query()
        except Exception:
            pass
        try:
            self.on_report_query()
        except Exception:
            pass

        self.apply_scale_by_window()
        self._sync_data_top_controls_to_report()
        self._sync_search_top_controls()
        self.refresh_main_data()
        self.refresh_data_tab()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        # MAIN/DATA 반응형 상한
        self._apply_main_data_responsive()
        # MAIN 로고는 로고 셀 크기에 맞춰 스케일
        try:
            self._rescale_logo_0127()
        except Exception:
            pass
        self._apply_data_top_compact()
        self._sync_data_top_controls_to_report()
        self._sync_search_top_controls()
        # SEARCH/ALARM/REPORT 스케일은 디바운스
        self._resize_debounce.start()

    def _apply_main_data_responsive(self):
        # ✅ MAIN/DATA 반응형 상한 + 비율 조정
        # MAIN: 상단(로고/현장명) 높이 확장, 그래프 하단 배치/높이 확장, 중간 셀(정보/KPI) 비율 보정
        # DATA: 상단 컨트롤 2배 확대, 카드(2x5) 빈공간만큼 확대, 전압/전류 표 유리 스타일 + 세로 2배

        # ---------------- MAIN ----------------
        main_h = self.tab_main.height() if hasattr(self, "tab_main") else self.height()
        mh = max(560, int(main_h))

        # (1) MAIN 상단 헤더(로고/현장명): 고정형(겹침 방지) + 10% 축소
        header_h = int(68 * getattr(self, '_scale', 1.0))
        header_h = max(60, min(90, header_h))
        for w in getattr(self, "_main_header_cards", []):
            try:
                w.setFixedHeight(header_h)
            except Exception:
                pass

        # (2) MAIN 그래프 높이 2배(하단 배치 전제)
        graph_h = int(mh * 0.60)
        graph_h = max(380, min(660, graph_h))
        if hasattr(self, "plot_inv"):
            self.plot_inv.setFixedHeight(graph_h)
        if hasattr(self, "plot_7d"):
            self.plot_7d.setFixedHeight(graph_h)

        # (3) MAIN 중간 셀(날짜/시간~탄소저감, KPI 5칸)도 전체 비율에 맞게 확장
        remain = mh - header_h - graph_h - 140
        remain = max(240, remain)

        info_h = int(remain * 0.45)
        kpi_h = int(remain * 0.55)

        info_h = max(80, min(190, info_h))
        kpi_h = max(96, min(220, kpi_h))

        for w in getattr(self, "_main_info_cells", []):
            try:
                w.setMinimumHeight(info_h)
            except Exception:
                pass
        for w in getattr(self, "_main_kpi_cells", []):
            try:
                w.setMinimumHeight(kpi_h)
            except Exception:
                pass

        # ---------------- DATA ----------------
        if not hasattr(self, "tab_data"):
            return

        data_h = self.tab_data.height()
        dh = max(560, int(data_h))
        s = float(getattr(self, "_scale", 1.0) or 1.0)
        base_pt = QApplication.font().pointSize() or 10

        # (1) DATA 상단 컨트롤(요청: 50% 축소)
        # base_pt는 이미 apply_scale_by_window()에서 가로 스케일을 반영하므로
        # 여기서 추가로 *s를 곱해 과대확대되지 않도록 합니다.
        ctl_h = int(36 * s)
        ctl_h = max(34, min(72, ctl_h))

        label_pt = max(9, int(base_pt * 0.80))  # -15%
        ctrl_pt = max(9, int(base_pt * 0.85))  # -15%

        for lab in [getattr(self, "lbl_data_inv", None), getattr(self, "lbl_data_date", None)]:
            if lab is None:
                continue
            f = QFont(lab.font())
            f.setBold(True)
            f.setPointSize(label_pt)
            lab.setFont(f)

        for w in [getattr(self, "data_inv", None), getattr(self, "data_date", None), getattr(self, "btn_data_query", None)]:
            if w is None:
                continue
            try:
                f = QFont(w.font())
                f.setBold(True)
                f.setPointSize(ctrl_pt)
                w.setFont(f)
                w.setMinimumHeight(ctl_h)
            except Exception:
                pass

        # (2) DATA 전압/전류 표: 세로 2배 + 글자 스케일
        mini_h = int(dh * 0.6)
        mini_h = max(540, min(420, mini_h))
        mini_h = max(460, min(480, int(mini_h * 1.10)))

        for box in getattr(self, "_data_mini_boxes", []):
            try:
                box.setFixedHeight(mini_h)
                if hasattr(box, "apply_scale"):
                    box.apply_scale(s, total_h=mini_h)
            except Exception:
                pass

        # (3) DATA 카드(2x5): 남는 공간만큼 확대
        # 대략적인 패딩/간격을 고려해 남는 높이를 계산
        pad = 140  # 상단컨트롤/여백/간격 추정치
        remain2 = dh - ctl_h - mini_h - pad
        remain2 = max(220, remain2)

        per_row = int((remain2 - 10) / 2)
        # 10개 정보 셀: 가능한 공간을 최대한 활용 (이전 0.8 축소 제거)
        cell_h = max(120, min(320, per_row))

        # 카드 자체를 고정하지 않고 최소 높이만 줘서 남는 공간을 채우도록 둠
        # (셀 내부가 작게 보이고 빈 공간이 생기는 현상 방지)
        title_pt = max(12, int(base_pt * 1.45))
        value_pt = max(18, int(base_pt * 2.10))

        for w in getattr(self, "_data_cells", []):
            try:
                w.setFixedHeight(int(cell_h * 0.95 * 0.90 * 0.80))  # 20% 축소(요청)
                w.setMaximumHeight(16777215)

                # 제목/값 구분선 + 폰트 확대 (DATA 탭)
                if hasattr(w, "lbl_title"):
                    w.lbl_title.setStyleSheet(
                        f"color:#93c5fd; font-weight:900; font-size:{title_pt}pt; "
                        f"padding-top:2px; padding-bottom:14px; "
                        f"border-bottom:2px solid rgba(255,255,255,180);"
                    )
                if hasattr(w, "lbl_val"):
                    w.lbl_val.setStyleSheet(
                        f"color:#e5e7eb; font-weight:900; font-size:{value_pt}pt; padding-top:6px;"
                    )
                if hasattr(w, "sep"):
                    w.sep.setFixedHeight(0)
                    w.sep.hide()
            except Exception:
                pass

    def apply_scale_by_window(self):
        """(기존 안정화) 스케일을 가로폭 기준으로만 계산"""
        w = max(1, self.width())
        s = w / float(self._ref_w)
        s = max(0.85, min(2.20, s))

        if abs(s - self._scale) < 0.01:
            return

        self._scale = s

        # 앱 전체 폰트(기준 폰트 * 스케일)
        new_pt = max(9, int(self._base_app_font_pt * s))
        cur_pt = QApplication.font().pointSize()
        if cur_pt != new_pt:
            f = QApplication.font()
            f.setPointSize(new_pt)
            QApplication.setFont(f)

        # SEARCH/ALARM/REPORT만 레이아웃 재계산
        if hasattr(self, "tbl_search"):
            self._tune_columns_search()
            self._schedule_search_layout_adjust()
        if hasattr(self, "tbl_alarm"):
            self._tune_columns_alarm()
            self._schedule_alarm_layout_adjust()
        if hasattr(self, "tbl_report"):
            self._tune_columns_report()
            self._schedule_report_layout_adjust()

        # MAIN/DATA 카드 폰트는 별도(원본 유지) → 반응형 높이만 조정
        self._apply_main_data_responsive()



    def _apply_data_top_compact(self):
        """DATA 탭 상단(인버터/날짜/조회) 영역을 ALARM 탭과 동일 크기로 정렬."""
        try:
            if not (hasattr(self, "data_inv") and hasattr(self, "data_date") and hasattr(self, "btn_data_query")):
                return

            # 기준: ALARM 상단 컨트롤
            ref_widgets = []
            if hasattr(self, "alarm_inv"):
                ref_widgets += [self.alarm_inv, self.alarm_from, self.alarm_to, self.btn_alarm_query]

            if ref_widgets:
                ref_h = max(w.sizeHint().height() for w in ref_widgets if w is not None)
                ref_f = QFont(ref_widgets[0].font())
            else:
                ref_h = max(32, self.data_inv.sizeHint().height())
                ref_f = QFont(QApplication.font())
                ref_f.setBold(True)

            # DATA: ALARM과 동일 높이/폰트
            for w in [getattr(self, "lbl_data_inv", None), getattr(self, "lbl_data_date", None), self.data_inv, self.data_date, self.btn_data_query]:
                if w is None:
                    continue
                w.setFont(ref_f)

            for w in [self.data_inv, self.data_date, self.btn_data_query]:
                w.setFixedHeight(max(30, int(ref_h)))

            for w in [getattr(self, "lbl_data_inv", None), getattr(self, "lbl_data_date", None)]:
                if w is None:
                    continue
                h = w.sizeHint().height()
                if h > 0:
                    w.setFixedHeight(max(20, int(h)))

        except Exception:
            pass

    def _sync_search_top_controls(self):
        """SEARCH 상단 컨트롤을 ALARM 기준보다 약간 크게(요청: 좀 더 키움)."""
        try:
            if not hasattr(self, "search_inv") or not hasattr(self, "btn_search_query"):
                return
            if not hasattr(self, "alarm_inv"):
                return

            base_font = QFont(self.alarm_inv.font())
            base_font.setBold(True)
            base_pt = base_font.pointSize() or (QApplication.font().pointSize() or 10)
            base_font.setPointSize(max(9, int(round(base_pt * 1.10))))

            base_h = max(
                self.alarm_inv.sizeHint().height(),
                self.alarm_from.sizeHint().height(),
                self.btn_alarm_query.sizeHint().height(),
                32,
            )
            h = int(round(base_h * 1.10))

            for w in [self.search_inv, self.search_from, self.search_to, self.btn_search_query,
                      getattr(self, "btn_search_xlsx", None), getattr(self, "btn_search_csv", None), getattr(self, "btn_search_html", None)]:
                if w is None:
                    continue
                w.setFont(base_font)
                w.setFixedHeight(h)
        except Exception:
            pass

    def _scale_cell27_fonts(self, cell: QWidget, title_mult: float = 1.0, value_mult: float = 1.0):
        """Cell(1/27) 카드의 제목/값 폰트를 개별 조정."""
        try:
            if hasattr(cell, "lbl_title"):
                f = QFont(cell.lbl_title.font())
                pt = f.pointSize() if f.pointSize() > 0 else 12
                f.setPointSize(max(8, int(round(pt * float(title_mult)))))
                f.setBold(True)
                cell.lbl_title.setFont(f)
            if hasattr(cell, "lbl_val"):
                f = QFont(cell.lbl_val.font())
                pt = f.pointSize() if f.pointSize() > 0 else 16
                f.setPointSize(max(10, int(round(pt * float(value_mult)))))
                f.setBold(True)
                cell.lbl_val.setFont(f)
        except Exception:
            pass

    def _sync_data_top_controls_to_report(self):
        """DATA 탭 상단(인버터/날짜/조회) 높이를 REPORT 탭 상단(구분~조회)과 유사하게 맞춤."""
        try:
            if not hasattr(self, "report_mode") or not hasattr(self, "data_inv"):
                return
            # REPORT 상단 컨트롤 높이 기준
            h = 0
            for w in (self.report_mode, self.report_from, self.report_to, self.btn_report_query):
                try:
                    h = max(h, int(w.sizeHint().height()))
                except Exception:
                    pass
            if h <= 0:
                return
            h = max(32, h)
            for w in (self.data_inv, self.data_date, self.btn_data_query, self.lbl_data_inv, self.lbl_data_date):
                try:
                    w.setFixedHeight(h)
                except Exception:
                    pass
        except Exception:
            pass


    def _init_glass_table(self, tbl: QTableWidget, compact: bool = False):
        tbl.setEditTriggers(QAbstractItemView.NoEditTriggers)
        tbl.setSelectionBehavior(QAbstractItemView.SelectRows)
        tbl.setSelectionMode(QAbstractItemView.SingleSelection if not compact else QAbstractItemView.NoSelection)
        tbl.setSortingEnabled(False)

        hdr = tbl.horizontalHeader()
        hdr.setSectionResizeMode(QHeaderView.Interactive)
        hdr.setStretchLastSection(True)
        hdr.setMinimumSectionSize(28)
        hdr.setDefaultAlignment(Qt.AlignCenter | Qt.AlignVCenter)

        tbl.verticalHeader().setVisible(False)
        tbl.setWordWrap(False)
        tbl.setItemDelegate(GlassItemDelegate(tbl))
        tbl.setAlternatingRowColors(False)

        hf = QFont(tbl.horizontalHeader().font())
        hf.setBold(True)
        hf.setPointSize(12)
        tbl.horizontalHeader().setFont(hf)

        # 바디 글자도 기본 Bold(테이블 스케일링 시 적용)
        try:
            bf = QFont(tbl.font())
            bf.setBold(True)
            tbl.setFont(bf)
        except Exception:
            pass

    def _build_ui(self):
        root = StarBackgroundWidget()
        self.setCentralWidget(root)

        root.setStyleSheet("""
        QWidget { background: transparent; color:#e5e7eb; }
        QLabel { background: transparent; }

        QTabWidget::pane {
            border:1px solid rgba(255,255,255,0.14);
            border-radius:12px;
            background: rgba(11,18,32,36);
        }
        QTabBar::tab {
            background: rgba(15,23,42,120);
            color:#dbeafe;
            padding:10px 18px;
            margin-right:6px;
            border:1px solid rgba(255,255,255,0.14);
            border-bottom:3px solid transparent;
            border-top-left-radius:10px;
            border-top-right-radius:10px;
            font-weight:900;
        }
        QTabBar::tab:selected {
            background: rgba(17,24,39,140);
            color:#ffffff;
            border-bottom:3px solid rgba(245,158,11,0.85);
        }

        /* 기존 카드 */
        QFrame#card {
            background: rgba(17,24,39,68);
            border:1px solid rgba(255,255,255,0.16);
            border-radius:14px;
        }
        QLabel#cellTitle { color:#93c5fd; font-size:12px; font-weight:900; }
        QFrame#cellSep { background: rgba(255,255,255,0.16); max-height:1px; min-height:1px; }

        QComboBox, QDateEdit, QLineEdit, QSpinBox {
            background: rgba(15,23,42,110);
            border:1px solid rgba(255,255,255,0.16);
            border-radius:10px;
            padding:6px 10px;
            color:#ffffff;
            font-weight:900;
        }

        QPushButton {
            background: rgba(15,23,42,120);
            border:1px solid rgba(255,255,255,0.16);
            border-radius:10px;
            padding:7px 12px;
            color:#ffffff;
            font-weight:900;
        }

        QTableWidget {
            background: rgba(11,18,32,16);
            border:1px solid rgba(255,255,255,0.16);
            border-radius:12px;
            gridline-color: rgba(255,255,255,0.14);
            selection-background-color: rgba(255,255,255,0.10);
            selection-color:#ffffff;
        }
        QHeaderView::section {
            background: rgba(17,24,39,78);
            color:#fde68a;
            border:1px solid rgba(255,255,255,0.16);
            padding:6px 8px;
            font-weight:900;
            text-align:center;
        }

        /* 1/27 MAIN/DATA 스타일 */
        QFrame#cell27 {
            background: rgba(15,23,42,120);
            border:1px solid rgba(0,0,0,220);
            border-radius:12px;
        }
        QLabel#cell27Title { color:#93c5fd; font-size:12px; font-weight:900; }
        QFrame#cell27Sep { background: rgba(255,255,255,180); }
        QLabel#cell27Value { color:#e5e7eb; }

        QLabel#miniTitle27 {
            background: rgba(250, 204, 21, 220);
            color:#111827;
            border:1px solid rgba(0,0,0,220);
            border-radius:10px;
            padding:8px;
            font-weight:900;
        }
        QLabel#miniHead27 {
            background: rgba(250, 204, 21, 220);
            color:#111827;
            border:1px solid rgba(0,0,0,220);
            border-radius:10px;
            font-weight:900;
        }
        QLabel#miniVal27 {
            background: rgba(255,255,255,230);
            color:#111827;
            border:1px solid rgba(0,0,0,220);
            border-radius:10px;
            font-weight:900;
        }

        /* DATA 유리 미니표 (전압/전류) */
        QFrame#glassMiniBox {
            background: transparent;
        }
        QLabel#glassMiniTitle {
            background: rgba(17,24,39,78);
            color:#fde68a;
            border:1px solid rgba(255,255,255,0.16);
            border-radius:12px;
            padding:10px 12px;
            font-weight:900;
        }
        QTableWidget#glassMiniTable {
            background: rgba(11,18,32,16);
            border:1px solid rgba(255,255,255,0.16);
            border-radius:12px;
            gridline-color: rgba(255,255,255,0.14);
        }
        """)

        outer = QVBoxLayout(root)
        outer.setContentsMargins(12, 12, 12, 12)
        outer.setSpacing(10)

        self.tabs = QTabWidget()
        outer.addWidget(self.tabs, 1)

        self.tab_main = QWidget()
        self.tab_data = QWidget()
        self.tab_search = QWidget()
        self.tab_alarm = QWidget()
        self.tab_report = QWidget()
        self.tab_setup = QWidget()

        self.tabs.addTab(self.tab_main, "Main")
        self.tabs.addTab(self.tab_data, "Data")
        self.tabs.addTab(self.tab_search, "Search")
        self.tabs.addTab(self.tab_alarm, "Alarm")
        self.tabs.addTab(self.tab_report, "Report")
        self.tabs.addTab(self.tab_setup, "Setup")

        # ✅ MAIN/DATA는 1/27 버전으로 구성
        self._build_main_0127()
        self._build_data_0127()

        # ✅ SEARCH/ALARM/REPORT/SETUP은 기존 유지(최근 안정화)
        self._build_search()
        self._build_alarm()
        self._build_report()
        self._build_setup()

        self.tabs.currentChanged.connect(self._on_tab_changed)

        # DATA 탭: 인버터/날짜 변경 시 즉시 갱신 + 탭 열려있을 때 주기적 갱신
        try:
            self.data_inv.currentIndexChanged.connect(lambda _=None: self.refresh_data_tab())
            self.data_date.dateChanged.connect(lambda _=None: self.refresh_data_tab())
        except Exception:
            pass

        self.timer_data = QTimer(self)
        self.timer_data.timeout.connect(self._tick_data_tab)
                # NOTE: config 키는 ui_refresh_ms 이지만, 인스턴스 변수는 refresh_ms로 보관
        self.timer_data.start(int(self.refresh_ms))

    def _tick_data_tab(self):
        """DATA 탭이 열려있을 때만 주기적으로 갱신"""
        try:
            if self.tabs.currentWidget() is self.tab_data:
                self.refresh_data_tab()
        except Exception:
            pass

    def _on_tab_changed(self, _idx: int):
        w = self.tabs.currentWidget()
        if w is self.tab_search:
            self._schedule_search_layout_adjust()
        elif w is self.tab_alarm:
            self._schedule_alarm_layout_adjust()
        elif w is self.tab_report:
            self._schedule_report_layout_adjust()

    # ---------------------------------------------------------------------
    # MAIN (1/27)
    # ---------------------------------------------------------------------
    def _load_logo_0127(self):
        """로고 원본을 로드하고, 로고 셀 크기에 맞게 자동 스케일"""
        self._logo_src_pix = None
        lp = p_app(self.cfg.get("logo_path", ""))
        if lp and os.path.exists(lp):
            px = QPixmap(lp)
            if not px.isNull():
                self._logo_src_pix = px
                self._rescale_logo_0127()
                return
        # 로고 없음
        self.lbl_logo.setPixmap(QPixmap())
        self.lbl_logo.setText("")

    def _rescale_logo_0127(self):
        """현재 로고 셀(카드) 크기에 맞춰 로고를 최대한 크게 표시"""
        if not hasattr(self, "lbl_logo"):
            return
        px = getattr(self, "_logo_src_pix", None)
        if px is None or px.isNull():
            return

        # 카드 내부 여백을 제외한 가용 영역 계산
        w = self.card_logo.width() if hasattr(self, "card_logo") else self.lbl_logo.width()
        h = self.card_logo.height() if hasattr(self, "card_logo") else self.lbl_logo.height()

        if hasattr(self, "card_logo") and self.card_logo.layout() is not None:
            mg = self.card_logo.layout().contentsMargins()
            w -= (mg.left() + mg.right())
            h -= (mg.top() + mg.bottom())

        w = max(40, int(w))
        h = max(24, int(h))
        self.lbl_logo.setPixmap(px.scaled(w, h, Qt.KeepAspectRatio, Qt.SmoothTransformation))

    def _build_main_0127(self):
        lay = QVBoxLayout(self.tab_main)
        lay.setContentsMargins(10, 10, 10, 10)
        lay.setSpacing(10)

        # 상단(로고/현장명) ✅ 세로높이 2배(반응형에서 최소높이 제어)
        header = QGridLayout()
        header.setHorizontalSpacing(10)
        header.setVerticalSpacing(10)

        self.card_logo = QFrame()
        self.card_logo.setObjectName("card")
        self.card_logo.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
        lgl = QHBoxLayout(self.card_logo)
        lgl.setContentsMargins(14, 10, 14, 10)
        self.lbl_logo = QLabel("")
        self.lbl_logo.setAlignment(Qt.AlignCenter)
        self.lbl_logo.setSizePolicy(QSizePolicy.Ignored, QSizePolicy.Ignored)
        lgl.addWidget(self.lbl_logo, 1)
        self._load_logo_0127()

        self.card_site = QFrame()
        self.card_site.setObjectName("card")
        self.card_site.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
        # ✅ (v21 유지) 상단 헤더(로고/현장명) 셀 높이 고정
        self.card_logo.setFixedHeight(68)
        self.card_site.setFixedHeight(68)
        lsl = QHBoxLayout(self.card_site)
        lsl.setContentsMargins(14, 10, 14, 10)
        self.lbl_site = QLabel(self.cfg.get("site_name", "REMS LOCAL"))
        self.lbl_site.setAlignment(Qt.AlignCenter)
        self.lbl_site.setStyleSheet("font-size:39px; font-weight:1000;")
        lsl.addWidget(self.lbl_site, 1)

        header.addWidget(self.card_logo, 0, 0, 1, 3)
        header.addWidget(self.card_site, 0, 3, 1, 9)
        for c in range(12):
            header.setColumnStretch(c, 1)
        lay.addLayout(header)

        # 날짜/시간~탄소저감량 ✅ 전체 비율에 맞게 확장(반응형에서 최소높이 제어)
        info = QGridLayout()
        info.setHorizontalSpacing(10)
        info.setVerticalSpacing(10)

        self.m_dt = Cell("날짜/시간", "-", 16)
        self.m_tilt = Cell("경사일사량(W/㎡)", "-", 16)
        self.m_modt = Cell("모듈온도(℃)", "-", 16)
        self.m_hori = Cell("수평일사량(W/㎡)", "-", 16)
        self.m_ambt = Cell("대기온도(℃)", "-", 16)
        self.m_co2 = Cell("탄소저감량(kg)", "0.00", 16)

        for w in (self.m_dt, self.m_tilt, self.m_modt, self.m_hori, self.m_ambt, self.m_co2):
            w.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)

        info.addWidget(self.m_dt,   0, 0, 1, 2)
        info.addWidget(self.m_tilt, 0, 2, 1, 2)
        info.addWidget(self.m_modt, 0, 4, 1, 2)
        info.addWidget(self.m_hori, 0, 6, 1, 2)
        info.addWidget(self.m_ambt, 0, 8, 1, 2)
        info.addWidget(self.m_co2,  0, 10, 1, 2)
        for c in range(12):
            info.setColumnStretch(c, 1)
        lay.addLayout(info)

        # KPI(5칸) ✅ 전체 비율에 맞게 확장(반응형에서 최소높이 제어)
        kpi = QGridLayout()
        kpi.setHorizontalSpacing(10)
        kpi.setVerticalSpacing(10)

        self.k_power = Cell("현재발전량(kW)", "-", 24)
        self.k_eff = Cell("역률(%)", "-", 24)
        self.k_state = StatusCell()
        self.k_today = Cell("금일 누적발전량(kWh)", "-", 22)
        self.k_total = Cell("총 누적발전량(MWh)", "-", 22)

        for w in (self.k_power, self.k_eff, self.k_state, self.k_today, self.k_total):
            w.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)

        kpi.addWidget(self.k_power, 0, 0)
        kpi.addWidget(self.k_eff,   0, 1)
        kpi.addWidget(self.k_state, 0, 2)
        kpi.addWidget(self.k_today, 0, 3)
        kpi.addWidget(self.k_total, 0, 4)
        for c in range(5):
            kpi.setColumnStretch(c, 1)
        lay.addLayout(kpi)

        # 그래프 2개 ✅ 최하단으로 이동 + 세로 2배(반응형에서 높이 제어)
        charts = QGridLayout()
        charts.setHorizontalSpacing(10)
        charts.setVerticalSpacing(10)

        self.plot_inv = BarChart("인버터별 현재발전량 (kW)", "kW")
        self.plot_7d = BarChart("7일간 발전실적 (kWh)", "kWh")
        charts.addWidget(self.plot_inv, 0, 0, 1, 6)
        charts.addWidget(self.plot_7d,  0, 6, 1, 6)

        for c in range(12):
            charts.setColumnStretch(c, 1)
        lay.addLayout(charts)

        # ✅ 반응형 높이 조절용 참조 목록
        self._main_header_cards = [self.card_logo, self.card_site]
        self._main_info_cells = [self.m_dt, self.m_tilt, self.m_modt, self.m_hori, self.m_ambt, self.m_co2]
        self._main_kpi_cells = [self.k_power, self.k_eff, self.k_state, self.k_today, self.k_total]

        # MAIN 탭 정보/발전량 셀 글자 비율(타이틀:값) → DATA 탭 '설비용량' 셀 느낌으로 통일
        for _c in (self._main_info_cells + self._main_kpi_cells):
            try:
                self._scale_cell27_fonts(_c, title_mult=1.25, value_mult=1.25)
            except Exception:
                pass


    def _fetch_latest_inv(self, con: sqlite3.Connection, inv_id: int) -> Optional[sqlite3.Row]:
        return con.execute("SELECT * FROM samples WHERE inv_id=? ORDER BY ts DESC LIMIT 1", (inv_id,)).fetchone()

    def _fetch_latest_sensor(self, con: sqlite3.Connection) -> Optional[sqlite3.Row]:
        return con.execute("SELECT * FROM samples WHERE inv_id=0 ORDER BY ts DESC LIMIT 1").fetchone()

    def _today_minmax_total(self, con, inv_id: int, day_iso: str):
        """Return (min_total_kwh, max_total_kwh) for the given day.

        NOTE: We intentionally use substr(ts,1,10)=YYYY-MM-DD to support both
        'YYYY-MM-DD HH:MM:SS' and 'YYYY-MM-DDTHH:MM:SS' stored timestamps.
        """
        q = """
            SELECT
                MIN(total_kwh) AS mn,
                MAX(total_kwh) AS mx
            FROM samples
            WHERE inv_id=?
              AND substr(ts,1,10)=?
              AND total_kwh IS NOT NULL
              AND COALESCE(comm_ok, 0)=1
        """
        r = con.execute(q, (inv_id, day_iso)).fetchone()
        if not r:
            return (None, None)
        try:
            mn = safe_float(r['mn'])
            mx = safe_float(r['mx'])
        except Exception:
            # fallback positional
            mn = safe_float(r[0]) if len(r) > 0 else None
            mx = safe_float(r[1]) if len(r) > 1 else None
        return (mn, mx)

    def _daily_kwh_7d(self, con: sqlite3.Connection) -> List[Tuple[str, float]]:
        today_d = date.today()
        days = [today_d - timedelta(days=i) for i in range(6, -1, -1)]  # old->new
        since = (today_d - timedelta(days=8)).isoformat()
        inv_ids = self.inv_ids
        if not inv_ids:
            return [(d.strftime("%m-%d"), 0.0) for d in days]

        placeholders = ",".join(["?"] * len(inv_ids))
        sql = f"""
        SELECT substr(ts,1,10) AS d, inv_id, MIN(total_kwh) mn, MAX(total_kwh) mx
        FROM samples
        WHERE inv_id IN ({placeholders})
          AND total_kwh IS NOT NULL
          AND substr(ts,1,10) >= ?
        GROUP BY d, inv_id
        """
        rows = con.execute(sql, (*inv_ids, since)).fetchall()

        day_sum: Dict[str, float] = {d.isoformat(): 0.0 for d in days}
        for r in rows:
            d = r["d"]
            mn = safe_float(r["mn"])
            mx = safe_float(r["mx"])
            if d in day_sum and mn is not None and mx is not None:
                day_sum[d] += max(0.0, (mx - mn) * self.scale_energy)

        out = []
        for d in days:
            out.append((d.strftime("%m-%d"), float(day_sum.get(d.isoformat(), 0.0))))
        return out

    def refresh_main_data(self):
        self.m_dt.set_value(datetime.now().strftime("%Y-%m-%d %H:%M:%S"))
        if not os.path.exists(self.db_path):
            return

        con = connect_db_ro(self.db_path)
        try:
            inv_rows = {inv: self._fetch_latest_inv(con, inv) for inv in self.inv_ids}
            sensor_row = self._fetch_latest_sensor(con)
            today_iso = date.today().isoformat()
            today_minmax = {inv: self._today_minmax_total(con, inv, today_iso) for inv in self.inv_ids}
            daily7 = self._daily_kwh_7d(con)
        finally:
            con.close()

        # 센서
        tilt = hori = ambt = modt = None
        if sensor_row is not None:
            tilt = pick_first(sensor_row, ["tilt_wm2", "tilt", "tilt_irr", "irr_tilt"])
            hori = pick_first(sensor_row, ["hori_wm2", "hori", "hori_irr", "irr_hori"])
            ambt = pick_first(sensor_row, ["amb_temp_c", "amb_temp", "ambient_temp", "temp"])
            modt = pick_first(sensor_row, ["mod_temp_c", "mod_temp", "module_temp", "surface_temp"])

        self.m_tilt.set_value(f"{tilt:.0f}" if tilt is not None else "-")
        self.m_hori.set_value(f"{hori:.0f}" if hori is not None else "-")
        self.m_ambt.set_value(f"{ambt:.1f}" if ambt is not None else "-")
        self.m_modt.set_value(f"{modt:.1f}" if modt is not None else "-")

        cap = float(self.cfg.get("capacity_kw", 3.7) or 3.7)
        inv_kw: List[float] = []
        inv_colors: List[str] = []
        inv_state_each: List[str] = []
        total_kw = 0.0
        sum_today = 0.0
        sum_total_kwh = 0.0
        err_list: List[str] = []

        for idx, inv in enumerate(self.inv_ids):
            name = self.inv_names[idx] if idx < len(self.inv_names) else f"인버터{idx+1}"
            r = inv_rows.get(inv)
            if r is None:
                inv_kw.append(0.0)
                inv_colors.append("#ef4444")
                inv_state_each.append("고장")
                err_list.append(f"통신끊김({name})")
                continue

            kw = float(pick_first(r, ["ac_kw", "pv_kw", "kw"]) or 0.0)
            inv_kw.append(kw)
            total_kw += kw

            tot0 = pick_first(r, ["total_kwh"])
            if tot0 is not None:
                sum_total_kwh += float(tot0) * self.scale_energy

            tdy0 = pick_first(r, ["today_kwh"])
            if tdy0 is not None:
                sum_today += float(tdy0) * self.scale_energy
            else:
                mn, mx = today_minmax.get(inv, (None, None))
                if mn is not None and mx is not None:
                    sum_today += max(0.0, (mx - mn) * self.scale_energy)

            st = safe_int(pick_first(r, ["st", "run_stop"]))
            fault = safe_int(pick_first(r, ["fault", "fault_code"])) or 0
            comm_ok = safe_int(pick_first(r, ["comm_ok"])) or 1
            comm_err = (r["comm_err"] if "comm_err" in r.keys() else None)

            if comm_ok == 0:
                state = "고장"
                inv_colors.append("#ef4444")
                err_list.append(f"통신끊김({name})")
            else:
                running = (st == 1) or (st is None and kw > 0.05)
                if running:
                    state = "작동"
                    inv_colors.append("#22c55e")
                else:
                    if fault != 0 and fault not in BENIGN_FAULTS:
                        state = "고장"
                        inv_colors.append("#ef4444")
                        err_list.append(f"{fault_label(int(fault))}({name})")
                    else:
                        state = "정지"
                        inv_colors.append("#fbbf24")

            inv_state_each.append(state)
            if comm_err:
                pass

        self.k_power.set_value(f"{total_kw:.1f}")
        eff = (total_kw / cap * 100.0) if cap > 0 else 0.0
        self.k_eff.set_value(f"{eff:.1f}")
        self.k_today.set_value(f"{sum_today:.2f}")
        self.k_total.set_value(f"{(sum_total_kwh / 1000.0):.3f}")

        if any(s == "고장" for s in inv_state_each):
            overall = "고장"
        elif any(s == "작동" for s in inv_state_each):
            overall = "작동"
        else:
            overall = "정지"
        self.k_state.set_status(overall, ", ".join(err_list) if err_list else None)

        co2 = sum_today * float(self.cfg.get("co2_kg_per_kwh", 0.466))
        self.m_co2.set_value(f"{co2:.2f}")

        self.plot_inv.update_bars(self.inv_names, inv_kw, colors=inv_colors)
        self.plot_7d.update_bars([d[0] for d in daily7], [d[1] for d in daily7], colors=["#38bdf8"] * len(daily7))

    # ---------------------------------------------------------------------
    # DATA (1/27)
    # ---------------------------------------------------------------------
    def _build_data_0127(self):
        lay = QVBoxLayout(self.tab_data)
        lay.setContentsMargins(10, 0, 10, 10)
        lay.setSpacing(10)

        # 상단 컨트롤
        top = QHBoxLayout()
        top.setSpacing(10)

        self.lbl_data_inv = QLabel("인버터")
        self.lbl_data_date = QLabel("날짜")

        self.data_inv = QComboBox()
        self.data_inv.setObjectName("dataTopCombo")
        self.data_inv.setMinimumWidth(240)
        for inv_id, name in zip(self.inv_ids, self.inv_names):
            self.data_inv.addItem(f"{name} (id={inv_id})", inv_id)

        self.data_date = QDateEdit()
        self.data_date.setObjectName("dataTopDate")
        self.data_date.setMinimumWidth(160)
        self.data_date.setCalendarPopup(True)
        self.data_date.setDisplayFormat("yyyy-MM-dd")
        self.data_date.setDate(QDate.currentDate())

        self.btn_data_query = QPushButton("조회")
        self.btn_data_query.setObjectName("dataTopBtn")
        self.btn_data_query.setMinimumWidth(120)
        self.btn_data_query.clicked.connect(self.refresh_data_tab)

        top.addWidget(self.lbl_data_inv)
        top.addWidget(self.data_inv, 2)
        top.addSpacing(10)
        top.addWidget(self.lbl_data_date)
        top.addWidget(self.data_date, 2)
        top.addSpacing(10)
        top.addWidget(self.btn_data_query, 1)
        top.addStretch(1)
        lay.addLayout(top, 0)

        self._apply_data_top_compact()
        # 카드 2행 5열(요청: 빈공간만큼 확대)
        grid = QGridLayout()
        grid.setHorizontalSpacing(10)
        grid.setVerticalSpacing(10)

        self.d_cap = Cell("설비용량(kW)", f"{float(self.cfg.get('capacity_kw', 3.7) or 3.7):.1f}", 20)
        self.d_pv_v = Cell("태양전지전압(V)", "-", 20)
        self.d_pv_a = Cell("태양전지전류(A)", "-", 20)
        self.d_pv_kw = Cell("태양전지전력(kW)", "-", 20)
        self.d_ac_kw = Cell("유효전력(kW)", "-", 20)
        self.d_pf = Cell("역률(%)", "-", 20)
        self.d_f = Cell("주파수(Hz)", "-", 20)
        self.d_today = Cell("일일발전량(kWh)", "-", 20)
        self.d_total = Cell("누적발전량(MWh)", "-", 20)
        self.d_state = StatusCell()

        # 요청: 특정 카드(설비용량/태양전지전압) 제목/값 폰트 1.5배
        self._scale_cell27_fonts(self.d_cap, title_mult=1.5, value_mult=1.5)
        self._scale_cell27_fonts(self.d_pv_v, title_mult=1.5, value_mult=1.5)

        items = [
            self.d_cap, self.d_pv_v, self.d_pv_a, self.d_pv_kw, self.d_ac_kw,
            self.d_pf, self.d_f, self.d_today, self.d_total, self.d_state
        ]
        self._data_cells = items

        # 셀이 공간을 채우도록 확장
        for w in items:
            w.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)

        r = 0
        c = 0
        for w in items:
            grid.addWidget(w, r, c)
            c += 1
            if c >= 5:
                r += 1
                c = 0

        for cc in range(5):
            grid.setColumnStretch(cc, 1)
        grid.setRowStretch(0, 1)
        grid.setRowStretch(1, 1)

        # ✅ grid에 stretch=1을 부여해 남는 높이를 카드가 채움
        lay.addLayout(grid, 1)

        # 전압/전류 표(요청: 최하단 배치 + 유리표 + 세로 2배 + 글자 확대)
        tables = QHBoxLayout()
        tables.setSpacing(12)
        self.tbl_v = GlassMini2x3("전압(V)")
        self.tbl_i = GlassMini2x3("전류(A)")
        self._data_mini_boxes = [self.tbl_v, self.tbl_i]

        self.tbl_v.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
        self.tbl_i.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)

        tables.addWidget(self.tbl_v, 1)
        tables.addWidget(self.tbl_i, 1)
        lay.addLayout(tables, 1)

        # 최초 1회 크기/폰트 맞춤
        self._apply_main_data_responsive()

    def _fetch_inv_last_of_day(self, con, inv_id: int, day_iso: str):
        """Fetch latest inverter row for given day.

        We prefer comm_ok=1 rows, and we use substr(ts,1,10) to be robust to
        ISO timestamps containing 'T'.
        """
        q = """
            SELECT *
            FROM samples
            WHERE inv_id=?
              AND substr(ts,1,10)=?
            ORDER BY COALESCE(comm_ok,0) DESC, ts DESC
            LIMIT 1
        """
        return con.execute(q, (inv_id, day_iso)).fetchone()
    def refresh_data_tab(self):
        """DATA 탭(1/27): 선택한 인버터/날짜 기준으로 samples 최신값 표시."""
        # 1) 입력값
        try:
            inv_id = int(self.data_inv.currentData() or (self.inv_ids[0] if self.inv_ids else 1))
        except Exception:
            inv_id = int(self.inv_ids[0]) if self.inv_ids else 1

        day_iso = self.data_date.date().toString('yyyy-MM-dd')

        # 2) DB 열기
        db_path = Path(self.db_path)
        if not db_path.exists():
            # 화면만 초기화
            for w in getattr(self, "_data_cells", []):
                try:
                    w.set_value("-")
                except Exception:
                    pass
            try:
                self.d_state.set_status("통신불가", "DB not found")
            except Exception:
                pass
            try:
                self.tbl_v.set_values(None, None, None)
                self.tbl_i.set_values(None, None, None)
            except Exception:
                pass
            return

        with connect_db_ro(str(db_path)) as con:
            row = self._fetch_inv_last_of_day(con, inv_id, day_iso)
            if row is None:
                row = con.execute(
                    "SELECT * FROM samples WHERE inv_id=? ORDER BY ts DESC LIMIT 1",
                    (inv_id,),
                ).fetchone()

            mn, mx = self._today_minmax_total(con, inv_id, day_iso)

        def _s(v, fmt="{:.1f}"):
            if v is None:
                return "-"
            try:
                return fmt.format(float(v))
            except Exception:
                return str(v)

        def _triplet_from_any(v):
            """v가 'a/b/c' 문자열이면 3개 float로 파싱. 실패하면 (None,None,None)."""
            if v is None:
                return (None, None, None)
            if isinstance(v, str) and "/" in v:
                parts = [p.strip() for p in v.split("/")[:3]]
                out = []
                for p in parts:
                    try:
                        out.append(float(p))
                    except Exception:
                        out.append(None)
                while len(out) < 3:
                    out.append(None)
                return tuple(out[:3])
            # 단일 숫자
            try:
                x = float(v)
                return (x, None, None)
            except Exception:
                return (None, None, None)

        # 3) row -> 값 추출
        rmap = {str(k).lower(): row[k] for k in row.keys()} if row is not None else {}

        comm_ok = int(rmap.get("comm_ok") or 0) if rmap else 0
        err = rmap.get("err") if rmap else None

        pv_v = pick_first(rmap, ["pv_v", "pv1_v", "pv_voltage", "dc_v", "pv1_dc_v"])
        pv_a = pick_first(rmap, ["pv_a", "pv1_a", "pv_current", "dc_a", "pv1_dc_a"])

        pv_kw = pick_first(rmap, ["pv_kw", "dc_kw", "pv_power_kw", "dc_power_kw", "input_kw", "dc_input_kw"])
        if pv_kw is None and pv_v is not None and pv_a is not None:
            pv_kw = (float(pv_v) * float(pv_a)) / 1000.0

        ac_kw = pick_first(rmap, ["ac_kw", "ac_power", "p_ac", "active_kw", "output_kw", "kw"])
        freq_hz = pick_first(rmap, ["f", "freq_hz", "frequency", "frequency_hz", "hz"])

        total_kwh = pick_first(rmap, ["total_kwh", "total", "total_energy_kwh", "cum_kwh", "kwh_total"])
        today_kwh = pick_first(rmap, ["today_kwh", "day_kwh", "daily_kwh", "today", "daily"])
        if today_kwh is None and mn is not None and mx is not None and mx >= mn:
            today_kwh = mx - mn

        # 전압/전류(3상): 우선 컬럼, 없으면 'v','i' 문자열 파싱 시도
        v1 = pick_first(rmap, ["v_rs", "v_r", "vr", "v1", "l1_v", "voltage1"])
        v2 = pick_first(rmap, ["v_st", "v_s", "vs", "v2", "l2_v", "voltage2"])
        v3 = pick_first(rmap, ["v_tr", "v_t", "vt", "v3", "l3_v", "voltage3"])

        i1 = pick_first(rmap, ["i_r", "i1", "ir", "l1_i", "current1"])
        i2 = pick_first(rmap, ["i_s", "i2", "is", "l2_i", "current2"])
        i3 = pick_first(rmap, ["i_t", "i3", "it", "l3_i", "current3"])

        if v1 is None and v2 is None and v3 is None:
            tv1, tv2, tv3 = _triplet_from_any(rmap.get("v"))
            v1 = tv1 if v1 is None else v1
            v2 = tv2 if v2 is None else v2
            v3 = tv3 if v3 is None else v3

        if i1 is None and i2 is None and i3 is None:
            ti1, ti2, ti3 = _triplet_from_any(rmap.get("i"))
            i1 = ti1 if i1 is None else i1
            i2 = ti2 if i2 is None else i2
            i3 = ti3 if i3 is None else i3

        # 단상 장비(또는 2/3상 미표기)일 때 L1만 있고 나머지 None이면 0.0으로 표시(로그와 동일)
        if v1 is not None and v2 is None and v3 is None:
            v2 = 0.0
            v3 = 0.0
        if i1 is not None and i2 is None and i3 is None:
            i2 = 0.0
            i3 = 0.0

        # 4) PF(%): 저장된 pf 우선, 없으면 ac_kw/(ΣV*I)로 계산
        pf = pick_first(rmap, ["pf", "power_factor", "pf_val", "cosphi", "cos_phi"])
        if pf is None and ac_kw is not None:
            s_va = 0.0
            for vv, ii in [(v1, i1), (v2, i2), (v3, i3)]:
                if vv is not None and ii is not None:
                    try:
                        s_va += float(vv) * float(ii)
                    except Exception:
                        pass
            s_kva = s_va / 1000.0
            if s_kva > 1e-6:
                pf = float(ac_kw) / s_kva
                if pf > 1.0:
                    pf = 1.0
                if pf < -1.0:
                    pf = -1.0

        pf_pct = None
        if pf is not None:
            try:
                pf = float(pf)
                pf_pct = (pf * 100.0) if abs(pf) <= 1.2 else pf
            except Exception:
                pf_pct = None

        # 5) 상단 카드(1/27 Cell) 업데이트
        try:
            cap_kw = float(self.cfg.get("capacity_kw", 0) or 0)
        except Exception:
            cap_kw = None

        self.d_cap.set_value(_s(cap_kw, "{:.1f}"))
        self.d_pv_v.set_value(_s(pv_v, "{:.1f}"))
        self.d_pv_a.set_value(_s(pv_a, "{:.1f}"))
        self.d_pv_kw.set_value(_s(pv_kw, "{:.2f}"))
        self.d_ac_kw.set_value(_s(ac_kw, "{:.2f}"))
        self.d_pf.set_value(_s(pf_pct, "{:.1f}"))
        self.d_f.set_value(_s(freq_hz, "{:.2f}"))
        self.d_today.set_value(_s(today_kwh, "{:.1f}"))
        self.d_total.set_value(_s((float(total_kwh) / 1000.0) if total_kwh is not None else None, "{:.3f}"))

        # 상태
        try:
            fault = int(float(pick_first(rmap, ["fault", "fault_code"]) or 0))
        except Exception:
            fault = 0

        if comm_ok != 1:
            st_text = "통신불가"
        else:
            if fault not in (0, None):
                # 48 = PV저전압은 야간에 흔함 → 발전이 거의 없으면 '대기' 처리
                if fault == 48 and (ac_kw is None or float(ac_kw) < 0.05):
                    st_text = "대기"
                else:
                    st_text = "고장"
            else:
                st_text = "작동" if (ac_kw is not None and float(ac_kw) > 0.05) else "정지"

        self.d_state.set_status(st_text, err)

        # 6) 하단 전압/전류 표
        try:
            self.tbl_v.set_values(v1, v2, v3)
            self.tbl_i.set_values(i1, i2, i3)
        except Exception:
            pass



    def _build_search(self):
        lay = QVBoxLayout(self.tab_search)
        lay.setContentsMargins(10, 0, 10, 6)
        lay.setSpacing(6)
        lay.setAlignment(Qt.AlignTop)

        top = QHBoxLayout()
        top.setSpacing(10)

        self.search_inv = QComboBox()
        self.search_inv.setMinimumWidth(260)
        self.search_inv.addItem("전체 인버터", -1)
        for i, inv in enumerate(self.inv_ids):
            name = self.inv_names[i] if i < len(self.inv_names) else f"인버터{i+1}"
            self.search_inv.addItem(f"{name} (id={inv})", inv)

        self.search_from = QDateEdit()
        self.search_from.setCalendarPopup(True)
        self.search_from.setDisplayFormat("yyyy-MM-dd")
        self.search_from.setDate(QDate.currentDate().addDays(-7))
        self.search_from.setMinimumWidth(160)

        self.search_to = QDateEdit()
        self.search_to.setCalendarPopup(True)
        self.search_to.setDisplayFormat("yyyy-MM-dd")
        self.search_to.setDate(QDate.currentDate())
        self.search_to.setMinimumWidth(160)

        self.btn_search_query = QPushButton("🔍 조회")
        self.btn_search_query.clicked.connect(self.on_search_query)

        # 저장 버튼(현재 표 내용 저장)
        self.btn_search_xlsx = QPushButton("엑셀 저장")
        self.btn_search_xlsx.clicked.connect(lambda: self._export_table_widget(self.tbl_search, "SEARCH", "xlsx"))
        self.btn_search_csv = QPushButton("CSV 저장")
        self.btn_search_csv.clicked.connect(lambda: self._export_table_widget(self.tbl_search, "SEARCH", "csv"))
        self.btn_search_html = QPushButton("HTML 저장")
        self.btn_search_html.clicked.connect(lambda: self._export_table_widget(self.tbl_search, "SEARCH", "html"))

        # ALARM과 비슷한 배치(상단 최상단)
        top.addWidget(self.search_inv)
        top.addWidget(QLabel("기간"))
        top.addWidget(self.search_from)
        top.addWidget(QLabel("~"))
        top.addWidget(self.search_to)
        top.addWidget(self.btn_search_query)
        top.addSpacing(10)
        top.addWidget(self.btn_search_xlsx)
        top.addWidget(self.btn_search_csv)
        top.addWidget(self.btn_search_html)
        top.addStretch(1)
        lay.addLayout(top)

        # 컨트롤 크기(알람보다 약간 크게)
        try:
            base_h = self.btn_alarm_query.sizeHint().height() if hasattr(self, "btn_alarm_query") else self.btn_search_query.sizeHint().height()
            base_f = QFont(self.btn_alarm_query.font()) if hasattr(self, "btn_alarm_query") else QFont(QApplication.font())
            base_f.setBold(True)
            base_f.setPointSize(max(10, int((base_f.pointSize() or 10) * 1.10)))
            h = max(32, int(base_h * 1.10))
            for w in [self.search_inv, self.search_from, self.search_to, self.btn_search_query,
                      self.btn_search_xlsx, self.btn_search_csv, self.btn_search_html]:
                w.setFont(base_f)
                w.setFixedHeight(h)
        except Exception:
            pass

        self.tbl_search = QTableWidget()
        self._init_glass_table(self.tbl_search)
        hf = QFont(self.tbl_search.horizontalHeader().font())
        hf.setBold(True)
        self.tbl_search.horizontalHeader().setFont(hf)

        self.tbl_search.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
        lay.addWidget(self.tbl_search, 1)

        bottom = QHBoxLayout()
        bottom.setSpacing(10)

        self.tbl_search_sum = QTableWidget()
        self._init_glass_table(self.tbl_search_sum, compact=True)
        self.tbl_search_sum.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Fixed)
        self.tbl_search_sum.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.tbl_search_sum.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        bottom.addWidget(self.tbl_search_sum, 3)

        self.search_total_card = InfoCell("총 누적 발전량(MWh)", "-", big=True, name="card")
        self.search_total_card.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Fixed)
        bottom.addWidget(self.search_total_card, 1)

        lay.addLayout(bottom)

        self._search_last_headers = []
        self._search_last_rows = []

    def _inv_name(self, inv_id: int) -> str:
        for i, inv in enumerate(self.inv_ids):
            if inv == inv_id:
                return self.inv_names[i] if i < len(self.inv_names) else f"인버터{i+1}"
        return f"인버터{inv_id}"

    def _search_headers(self) -> List[str]:
        return [
            "No","수집시간(10분)","인버터 ID","인버터 명","설비용량(kW)",
            "태양전지전압(V)","태양전지전류(A)","태양전지전력(kW)","유효전력(kW)",
            "역률(%)","주파수(Hz)","금일발전량(kWh)","총 누적 발전량(MWh)",
            "L1전압(V)","L2전압(V)","L3전압(V)","L1전류(A)","L2전류(A)","L3전류(A)",
        ]

    def on_search_query(self):
        inv_sel = int(self.search_inv.currentData())
        inv_ids = self.inv_ids if inv_sel == -1 else [inv_sel]

        d1 = self.search_from.date().toString("yyyy-MM-dd")
        d2 = self.search_to.date().toString("yyyy-MM-dd")
        ts_from = f"{d1} 00:00:00"
        ts_to = f"{d2} 23:59:59"

        if not os.path.exists(self.db_path):
            return

        con = connect_db_ro(self.db_path)
        try:
            rows = fetch_samples_10min(con, inv_ids, ts_from, ts_to, extra_where=" AND inv_id != 0 ", extra_params=())
        finally:
            con.close()

        headers = self._search_headers()
        out_rows: List[List[Any]] = []
        cap = float(self.cfg.get("capacity_kw", 0.0) or 0.0)

        for idx, r in enumerate(rows, start=1):
            inv_id = safe_int(r["inv_id"]) if "inv_id" in r.keys() else 0
            inv_name = self._inv_name(inv_id)

            pv_v = pick_first(r, ["pv_v"]) or 0.0
            pv_a = pick_first(r, ["pv_a"]) or 0.0
            pv_kw = pick_first(r, ["pv_kw"]) or 0.0
            ac_kw = pick_first(r, ["ac_kw", "kw"]) or 0.0
            freq = pick_first(r, ["freq_hz"]) or 0.0
            pv_v = safe_float(pick_first(r, ["pv_v", "pv_voltage", "dc_v", "pv_vlt"]))
            pv_a = safe_float(pick_first(r, ["pv_a", "pv_current", "dc_a", "pv_amp"]))
            pv_kw = safe_float(pick_first(r, ["pv_kw", "dc_kw", "pv_power_kw"]))
            if pv_kw is None and pv_v is not None and pv_a is not None:
                pv_kw = (pv_v * pv_a) / 1000.0

            eff_pct = None
            try:
                if ac_kw is not None and pv_kw is not None and pv_kw > 0.01:
                    eff_pct = (float(ac_kw) / float(pv_kw)) * 100.0
            except Exception:
                eff_pct = None
            eff_txt = "-" if eff_pct is None else f"{eff_pct:.1f}"

            today_kwh = pick_first(r, ["today_kwh"])
            total_kwh = pick_first(r, ["total_kwh"])

            v1 = safe_float(pick_first(r, ["v1", "v_l1", "l1_v", "v_r", "v_rs", "vr", "v"])) or 0.0
            v2 = safe_float(pick_first(r, ["v2", "v_l2", "l2_v", "v_s", "v_st", "vs"])) or 0.0
            v3 = safe_float(pick_first(r, ["v3", "v_l3", "l3_v", "v_t", "v_tr", "vt"])) or 0.0
            i1 = safe_float(pick_first(r, ["i1", "i_l1", "l1_i", "i_r", "ir", "i"])) or 0.0
            i2 = safe_float(pick_first(r, ["i2", "i_l2", "l2_i", "i_s", "is"])) or 0.0
            i3 = safe_float(pick_first(r, ["i3", "i_l3", "l3_i", "i_t", "it"])) or 0.0

            ts_txt = trim_ts_minute(r["ts"] if "ts" in r.keys() else "")

            out_rows.append([
                idx,
                ts_txt,
                inv_id,
                inv_name,
                f"{cap:.1f}",
                f"{pv_v:.1f}",
                f"{pv_a:.1f}",
                f"{pv_kw:.1f}",
                f"{ac_kw:.1f}",
                eff_txt,
                f"{freq:.2f}",
                f"{(0.0 if today_kwh is None else float(today_kwh) * self.scale_energy):.1f}",
                f"{(0.0 if total_kwh is None else float(total_kwh) * self.scale_energy / 1000.0):.3f}",
                f"{float(v1):.1f}",
                f"{float(v2):.1f}",
                f"{float(v3):.1f}",
                f"{float(i1):.1f}",
                f"{float(i2):.1f}",
                f"{float(i3):.1f}",
            ])

        self._search_last_headers = headers
        self._search_last_rows = out_rows

        self._fill_table(self.tbl_search, headers, out_rows, no_col=0, set_item_font=False)

        idx_map = {h: i for i, h in enumerate(headers)}
        total_col = idx_map["총 누적 발전량(MWh)"]
        total_value = "-"
        if out_rows:
            try:
                total_value = f"{float(out_rows[-1][total_col]):.3f}"
            except Exception:
                total_value = "-"
        self.search_total_card.set_value(total_value)

        cols = ["태양전지전력(kW)", "유효전력(kW)", "금일발전량(kWh)"]
        col_indexes = [idx_map[c] for c in cols]
        summary = calc_summary_numeric(out_rows, col_indexes, [True, True, True], [1, 1, 1])
        self._fill_summary_table(self.tbl_search_sum, cols, summary)

        self._tune_columns_search()
        self._schedule_search_layout_adjust()



    def _tune_columns_search(self):
        tbl = self.tbl_search
        if tbl.columnCount() <= 0:
            return

        # 0~L3전류(A)까지 자동너비
        try:
            tbl.resizeColumnsToContents()
        except Exception:
            pass

        # 수집시간(10분) 열(1번)은 '헤더'가 아니라 '데이터' 폭 기준으로
        try:
            time_col = 1
            fm = QFontMetrics(tbl.font())
            max_w = 0
            for r in range(min(tbl.rowCount(), 300)):
                it = tbl.item(r, time_col)
                if not it:
                    continue
                t = it.text() or ""
                max_w = max(max_w, fm.horizontalAdvance(t) + 24)
            if max_w > 0:
                tbl.setColumnWidth(time_col, max(120, min(320, int(max_w))))
        except Exception:
            pass

    def _schedule_search_layout_adjust(self):
        if self._search_layout_pending:
            return
        self._search_layout_pending = True
        QTimer.singleShot(0, self._apply_search_layout_adjust)

    def _apply_bottom_area_scale(self, tbl_sum: QTableWidget, card: InfoCell, scale_mult: float):
        base_app_pt = QApplication.font().pointSize() or 10
        target_pt = max(9, int(base_app_pt * scale_mult))

        tf = QFont()
        tf.setBold(True)
        tf.setPointSize(target_pt)
        tbl_sum.setFont(tf)

        hf = QFont(tbl_sum.horizontalHeader().font())
        hf.setBold(True)
        hf.setPointSize(max(9, int(target_pt * 0.95)))
        tbl_sum.horizontalHeader().setFont(hf)

        for r in range(tbl_sum.rowCount()):
            for c in range(tbl_sum.columnCount()):
                it = tbl_sum.item(r, c)
                if not it:
                    continue
                f = QFont()
                f.setBold(True)
                f.setPointSize(target_pt)
                it.setFont(f)
                it.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)

        tbl_sum.resizeRowsToContents()
        card.apply_scale(self._scale * scale_mult)

    def _fit_table_to_contents_no_scroll(self, tbl: QTableWidget, extra_pad: int = 6) -> int:
        tbl.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        tbl.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)

        tbl.resizeRowsToContents()
        header_h = tbl.horizontalHeader().height()
        frame = tbl.frameWidth() * 2
        body_h = sum(tbl.rowHeight(r) for r in range(tbl.rowCount()))
        fixed_h = header_h + body_h + frame + extra_pad
        tbl.setFixedHeight(int(fixed_h))
        return int(fixed_h)

    def _compute_top_row_height(self, tab: QWidget, tbl_top: QTableWidget, visible_rows: int, bottom_h: int, pad_mult: float = 1.0) -> int:
        lay = tab.layout()
        m = lay.contentsMargins() if lay else None
        sp = lay.spacing() if lay else 10
        pad = int(((m.bottom() if m else 10) + sp + 6) * pad_mult)  # 여백 최소화(표 세로 확장)

        top_y = tbl_top.y()
        tab_h = tab.height()
        max_tbl_h = tab_h - top_y - bottom_h - pad

        header_h = tbl_top.horizontalHeader().height()
        frame = tbl_top.frameWidth() * 2
        hsb_h = tbl_top.horizontalScrollBar().sizeHint().height() if tbl_top.horizontalScrollBar().isVisible() else 0
        usable = max(80, int(max_tbl_h) - header_h - frame - hsb_h)
        row_h_fill = int(usable / visible_rows) if visible_rows > 0 else 18
        return row_h_fill

    def _apply_top_table_fit(self, tab: QWidget, tbl_top: QTableWidget, visible_rows: int, bottom_h: int, pad_mult: float = 1.0):
        row_h = self._compute_top_row_height(tab, tbl_top, visible_rows, bottom_h, pad_mult=pad_mult)
        row_h = max(16, row_h)

        # ✅ 표가 커질 때 글자도 같이 커지도록(요청사항)
        pt = int(row_h * 0.48)
        pt = max(9, min(20, pt))
        try:
            bf = QFont(tbl_top.font())
            bf.setBold(True)
            bf.setPointSize(pt)
            tbl_top.setFont(bf)
            hf = QFont(tbl_top.horizontalHeader().font())
            hf.setBold(True)
            hf.setPointSize(max(9, min(20, int(pt * 0.95))))
            tbl_top.horizontalHeader().setFont(hf)
        except Exception:
            pass

        header_h = tbl_top.horizontalHeader().height()
        frame = tbl_top.frameWidth() * 2
        hsb_h = tbl_top.horizontalScrollBar().sizeHint().height() if tbl_top.horizontalScrollBar().isVisible() else 0

        for r in range(tbl_top.rowCount()):
            tbl_top.setRowHeight(r, row_h)

        final_tbl_h = header_h + (visible_rows * row_h) + frame + hsb_h
        tbl_top.setFixedHeight(int(final_tbl_h))


    def _apply_top_table_fit_keep(self, tab: QWidget, tbl_top: QTableWidget, visible_rows: int, bottom_h: int, pad_mult: float = 1.0):
        """SEARCH 전용: 폰트/셀 높이는 유지하고, 표 높이만 20행 기준으로 확보."""
        try:
            # 현재 행 높이(0행 기준)
            base_row_h = tbl_top.rowHeight(0) if tbl_top.rowCount() > 0 else 24
            if base_row_h <= 0:
                base_row_h = 24

            # 레이아웃 여유 계산(가능하면 화면에 맞게만)
            row_h = base_row_h

            header_h = tbl_top.horizontalHeader().height()
            frame = tbl_top.frameWidth() * 2
            hsb_h = tbl_top.horizontalScrollBar().sizeHint().height() if tbl_top.horizontalScrollBar().isVisible() else 0

            # 표 높이(20행)
            final_tbl_h = header_h + (visible_rows * row_h) + frame + hsb_h
            tbl_top.setFixedHeight(int(final_tbl_h))
        except Exception:
            pass



    def _apply_search_layout_adjust(self):
        self._search_layout_pending = False

        key = (self.tab_search.width(), self.tab_search.height(), round(self._scale, 2),
               self.tbl_search.rowCount(), self.tbl_search_sum.rowCount(), self.tbl_search_sum.columnCount())
        if key == self._search_layout_key:
            return
        self._search_layout_key = key

        # 하단(요약/카드) 높이 고정
        desired = 1.35
        scale_mult = desired
        try:
            self._apply_bottom_area_scale(self.tbl_search_sum, self.search_total_card, scale_mult)
            h_sum = self._fit_table_to_contents_no_scroll(self.tbl_search_sum)
            self.search_total_card.setFixedHeight(h_sum)
        except Exception:
            pass

        bottom_h = max(self.tbl_search_sum.height(), self.search_total_card.height())

        # ✅ SEARCH: 폰트/셀 크기는 유지하고 20행이 보이도록 표 높이만 확보
        self._apply_top_table_fit_keep(self.tab_search, self.tbl_search, visible_rows=20, bottom_h=bottom_h, pad_mult=0.80)

    def _fill_table(self, tbl: QTableWidget, headers: List[str], rows: List[List[Any]], no_col: int = 0, set_item_font: bool = True):
        tbl.clear()
        tbl.setColumnCount(len(headers))
        tbl.setRowCount(len(rows))
        tbl.setHorizontalHeaderLabels(headers)

        base_pt = tbl.font().pointSize() or (QApplication.font().pointSize() or 10)

        for r_idx, row in enumerate(rows):
            for c_idx, val in enumerate(row):
                it = QTableWidgetItem(str(val))
                it.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
                if set_item_font:
                    f = QFont()
                    f.setBold(True)
                    if c_idx == no_col:
                        f.setPointSize(max(8, int(base_pt * 1.10)))
                    else:
                        f.setPointSize(max(8, base_pt))
                    it.setFont(f)
                tbl.setItem(r_idx, c_idx, it)

        tbl.resizeRowsToContents()

    def _fill_summary_table(self, tbl: QTableWidget, cols: List[str], summary: Dict[str, List[str]]):
        keys = ["최대값", "최소값", "합계", "평균"]
        headers = ["구분"] + cols

        tbl.clear()
        tbl.setColumnCount(len(headers))
        tbl.setRowCount(len(keys))
        tbl.setHorizontalHeaderLabels(headers)

        for r, k in enumerate(keys):
            it0 = QTableWidgetItem(k)
            it0.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
            f0 = QFont(); f0.setBold(True); it0.setFont(f0)
            tbl.setItem(r, 0, it0)

            vals = summary.get(k, ["-"] * len(cols))
            for i in range(len(cols)):
                it = QTableWidgetItem(vals[i])
                it.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
                f1 = QFont(); f1.setBold(True); it.setFont(f1)
                tbl.setItem(r, i + 1, it)

        tbl.horizontalHeader().setSectionResizeMode(QHeaderView.Stretch)
        tbl.resizeRowsToContents()



    # ---------------- 내보내기(현재 표 내용 기준) ----------------
    def _snapshot_table(self, tbl: QTableWidget) -> tuple[list[str], list[list[str]]]:
        headers: list[str] = []
        rows: list[list[str]] = []

        for c in range(tbl.columnCount()):
            hi = tbl.horizontalHeaderItem(c)
            headers.append(hi.text() if hi else f"C{c}")

        for r in range(tbl.rowCount()):
            row: list[str] = []
            for c in range(tbl.columnCount()):
                it = tbl.item(r, c)
                row.append(it.text() if it else "")
            rows.append(row)

        return headers, rows

    def _export_table_widget(self, tbl: QTableWidget, tag: str, fmt: str):
        headers, rows = self._snapshot_table(tbl)
        if not headers:
            QMessageBox.information(self, "저장", "저장할 데이터가 없습니다.")
            return

        now = datetime.now().strftime("%Y%m%d_%H%M%S")
        base = f"{tag}_{now}"

        ext_map = {"xlsx": "xlsx", "csv": "csv", "html": "html"}
        ext = ext_map.get(fmt, fmt)
        suggest = str(Path.cwd() / f"{base}.{ext}")

        path, _ = QFileDialog.getSaveFileName(self, "저장", suggest, f"*.{ext}")
        if not path:
            return
        if not path.lower().endswith(f".{ext}"):
            path = f"{path}.{ext}"

        try:
            if fmt == "csv":
                self._write_csv(path, headers, rows)
            elif fmt == "html":
                self._write_html(path, headers, rows, title=tag)
            elif fmt == "xlsx":
                self._write_xlsx(path, headers, rows, sheet=tag)
            else:
                raise ValueError(f"unknown format: {fmt}")
        except Exception as e:
            QMessageBox.critical(self, "저장 실패", f"저장 중 오류가 발생했습니다.\n\n{e}")
            return

        QMessageBox.information(self, "저장", f"저장이 완료되었습니다.\n\n{path}")

    def _write_csv(self, path: str, headers: list[str], rows: list[list[str]]):
        with open(path, "w", newline="", encoding="utf-8-sig") as f:
            w = csv.writer(f)
            w.writerow(headers)
            w.writerows(rows)

    def _write_html(self, path: str, headers: list[str], rows: list[list[str]], title: str = ""):
        th = "".join([f"<th>{html_escape(h)}</th>" for h in headers])
        trs = []
        for row in rows:
            tds = "".join([f"<td>{html_escape(str(v))}</td>" for v in row])
            trs.append(f"<tr>{tds}</tr>")
        body = "\n".join(trs)

        html = f"""<!doctype html>
<html lang='ko'>
<head>
<meta charset='utf-8'>
<title>{html_escape(title)}</title>
<style>
body{{font-family:Arial,'Malgun Gothic',sans-serif; margin:16px;}}
table{{border-collapse:collapse; width:100%;}}
th,td{{border:1px solid #999; padding:6px 8px; font-size:12px;}}
th{{background:#f3f4f6; text-align:center;}}
td{{text-align:center;}}
</style>
</head>
<body>
<h3>{html_escape(title)}</h3>
<table>
<thead><tr>{th}</tr></thead>
<tbody>
{body}
</tbody>
</table>
</body>
</html>"""

        with open(path, "w", encoding="utf-8") as f:
            f.write(html)

    def _write_xlsx(self, path: str, headers: list[str], rows: list[list[str]], sheet: str = "DATA"):
        try:
            from openpyxl import Workbook
            from openpyxl.styles import Font, Alignment
            from openpyxl.utils import get_column_letter
        except Exception as e:
            raise RuntimeError("openpyxl이 필요합니다. (설치: pip install openpyxl)") from e

        wb = Workbook()
        ws = wb.active
        ws.title = sheet[:31] if sheet else "DATA"

        bold = Font(bold=True)
        center = Alignment(horizontal="center", vertical="center")

        for c, h in enumerate(headers, start=1):
            cell = ws.cell(row=1, column=c, value=h)
            cell.font = bold
            cell.alignment = center

        for r_idx, row in enumerate(rows, start=2):
            for c_idx, val in enumerate(row, start=1):
                ws.cell(row=r_idx, column=c_idx, value=val)

        # auto width (상위 200행만 기준)
        max_rows = min(len(rows) + 1, 201)
        for c in range(1, len(headers) + 1):
            max_len = 0
            for rr in range(1, max_rows + 1):
                v = ws.cell(row=rr, column=c).value
                l = len(str(v)) if v is not None else 0
                if l > max_len:
                    max_len = l
            ws.column_dimensions[get_column_letter(c)].width = min(60, max(8, max_len + 2))

        wb.save(path)

    # ---------------------------------------------------------------------
    # ALARM (기존 유지 형태)
    # ---------------------------------------------------------------------


    def _build_alarm(self):
        lay = QVBoxLayout(self.tab_alarm)
        lay.setContentsMargins(10, 10, 10, 10)
        lay.setSpacing(10)

        top = QHBoxLayout()
        top.setSpacing(10)

        self.alarm_inv = QComboBox()
        self.alarm_inv.setMinimumWidth(240)
        self.alarm_inv.addItem("전체 인버터", -1)
        for i, inv in enumerate(self.inv_ids):
            name = self.inv_names[i] if i < len(self.inv_names) else f"인버터{i+1}"
            self.alarm_inv.addItem(f"{name} (id={inv})", inv)

        self.alarm_from = QDateEdit()
        self.alarm_from.setCalendarPopup(True)
        self.alarm_from.setDisplayFormat("yyyy-MM-dd")
        self.alarm_from.setDate(QDate.currentDate().addDays(-7))
        self.alarm_from.setMinimumWidth(160)

        self.alarm_to = QDateEdit()
        self.alarm_to.setCalendarPopup(True)
        self.alarm_to.setDisplayFormat("yyyy-MM-dd")
        self.alarm_to.setDate(QDate.currentDate())
        self.alarm_to.setMinimumWidth(160)

        self.btn_alarm_query = QPushButton("🔍 조회")
        self.btn_alarm_query.clicked.connect(self.on_alarm_query)

        # 저장 버튼(현재 표 내용 저장)
        self.btn_alarm_xlsx = QPushButton("엑셀 저장")
        self.btn_alarm_xlsx.clicked.connect(lambda: self._export_table_widget(self.tbl_alarm, "ALARM", "xlsx"))
        self.btn_alarm_csv = QPushButton("CSV 저장")
        self.btn_alarm_csv.clicked.connect(lambda: self._export_table_widget(self.tbl_alarm, "ALARM", "csv"))
        self.btn_alarm_html = QPushButton("HTML 저장")
        self.btn_alarm_html.clicked.connect(lambda: self._export_table_widget(self.tbl_alarm, "ALARM", "html"))

        top.addWidget(self.alarm_inv)
        top.addWidget(QLabel("기간"))
        top.addWidget(self.alarm_from)
        top.addWidget(QLabel("~"))
        top.addWidget(self.alarm_to)
        top.addWidget(self.btn_alarm_query)
        top.addSpacing(10)
        top.addWidget(self.btn_alarm_xlsx)
        top.addWidget(self.btn_alarm_csv)
        top.addWidget(self.btn_alarm_html)
        top.addStretch(1)
        lay.addLayout(top)

        self.tbl_alarm = QTableWidget()
        self._init_glass_table(self.tbl_alarm)
        self.tbl_alarm.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
        lay.addWidget(self.tbl_alarm, 1)

        bottom = QHBoxLayout()
        bottom.setSpacing(10)
        self.alarm_total_card = InfoCell("알람 건수", "-", big=True, name="card")
        bottom.addStretch(1)
        bottom.addWidget(self.alarm_total_card, 0)
        lay.addLayout(bottom)

        self._alarm_last_headers = []
        self._alarm_last_rows = []


    def _alarm_headers(self) -> List[str]:
        return ["No", "수집 시간", "인버터 ID", "인버터 명", "구분", "값", "내용"]


    def on_alarm_query(self):
        inv_sel = int(self.alarm_inv.currentData())
        inv_ids = self.inv_ids if inv_sel == -1 else [inv_sel]

        d1 = self.alarm_from.date().toString("yyyy-MM-dd")
        d2 = self.alarm_to.date().toString("yyyy-MM-dd")
        ts_from = f"{d1} 00:00:00"
        ts_to = f"{d2} 23:59:59"

        headers = self._alarm_headers()

        if not os.path.exists(self.db_path):
            self._fill_table(self.tbl_alarm, headers, [], no_col=0, set_item_font=False)
            self.alarm_total_card.set_value("0")
            return

        con = connect_db_ro(self.db_path)
        try:
            rows = fetch_samples_10min(
                con,
                inv_ids,
                ts_from,
                ts_to,
                extra_where=" AND inv_id != 0 ",
                extra_params=(),
                limit=5000,
            )
        finally:
            try:
                con.close()
            except Exception:
                pass

        out_rows: list[list[str]] = []

        # 상태 변화 감지용(인버터별)
        last_comm_ok: dict[int, int | None] = {i: None for i in inv_ids}
        last_fault: dict[int, int | None] = {i: None for i in inv_ids}
        last_st: dict[int, int | None] = {i: None for i in inv_ids}
        comm_fail_cnt: dict[int, int] = {i: 0 for i in inv_ids}

        idx = 1
        for r in rows:
            inv_id = safe_int(pick_first(r, ["inv_id"])) or 0
            if inv_id not in inv_ids:
                continue
            inv_name = self._inv_name(inv_id)

            ts_raw = str(pick_first(r, ["ts"]) or "")
            ts_txt = ts_raw.replace("T", " ")[:19]

            comm_ok = safe_int(pick_first(r, ["comm_ok"]))
            fault = safe_int(pick_first(r, ["fault", "fault_code"]))
            st = safe_int(pick_first(r, ["st", "run_stop"]))
            comm_err = str(pick_first(r, ["err", "comm_err"]) or "").strip()

            # --- COMM: 사소한 통신불량(단발성) 제거 ---
            if comm_ok is not None:
                if comm_ok == 0:
                    comm_fail_cnt[inv_id] = comm_fail_cnt.get(inv_id, 0) + 1
                else:
                    comm_fail_cnt[inv_id] = 0

                prev = last_comm_ok.get(inv_id)
                last_comm_ok[inv_id] = comm_ok

                # 2회 연속 실패부터 "통신불량"으로 기록
                if comm_ok == 0 and comm_fail_cnt[inv_id] == 2:
                    msg = "통신불량" if not comm_err else f"통신불량: {comm_err}"
                    out_rows.append([str(idx), ts_txt, str(inv_id), inv_name, "COMM", "-", msg])
                    idx += 1
                # 복구 이벤트
                if comm_ok == 1 and prev == 0:
                    out_rows.append([str(idx), ts_txt, str(inv_id), inv_name, "COMM", "-", "통신복구"]) 
                    idx += 1

            # --- FAULT (benign 제외, 변화시만) ---
            if fault is not None:
                prev_f = last_fault.get(inv_id)
                last_fault[inv_id] = fault
                if fault != 0 and fault not in BENIGN_FAULTS and fault != prev_f:
                    out_rows.append([str(idx), ts_txt, str(inv_id), inv_name, "FAULT", str(fault), fault_label(int(fault))])
                    idx += 1

            # --- RUN/STOP 변화 기록(요청) ---
            if st is not None:
                prev_s = last_st.get(inv_id)
                last_st[inv_id] = st
                if prev_s is None:
                    continue
                if st != prev_s:
                    if st == 1:
                        out_rows.append([str(idx), ts_txt, str(inv_id), inv_name, "RUN", "1", "정상 작동 시작"]) 
                    else:
                        out_rows.append([str(idx), ts_txt, str(inv_id), inv_name, "STOP", "0", "정지"]) 
                    idx += 1

        self._alarm_last_headers = headers
        self._alarm_last_rows = out_rows

        self._fill_table(self.tbl_alarm, headers, out_rows, no_col=0, set_item_font=False)
        self.alarm_total_card.set_value(str(len(out_rows)))

        self._tune_columns_alarm()
        self._schedule_alarm_layout_adjust()


    def _tune_columns_alarm(self):
        tbl = self.tbl_alarm
        if tbl.columnCount() <= 0:
            return

        try:
            tbl.resizeColumnsToContents()
        except Exception:
            pass

        # '내용'은 남은 공간 전부 사용
        try:
            last = tbl.columnCount() - 1
            hh = tbl.horizontalHeader()
            hh.setSectionResizeMode(QHeaderView.Interactive)
            hh.setSectionResizeMode(last, QHeaderView.Stretch)
        except Exception:
            pass

    def _schedule_alarm_layout_adjust(self):
        if self._alarm_layout_pending:
            return
        self._alarm_layout_pending = True
        QTimer.singleShot(0, self._apply_alarm_layout_adjust)

    def _apply_alarm_layout_adjust(self):
        self._alarm_layout_pending = False
        key = (self.tab_alarm.width(), self.tab_alarm.height(), round(self._scale, 2), self.tbl_alarm.rowCount())
        if key == self._alarm_layout_key:
            return
        self._alarm_layout_key = key

        bottom_h = self.alarm_total_card.sizeHint().height() + 20
        self._apply_top_table_fit(self.tab_alarm, self.tbl_alarm, visible_rows=20, bottom_h=bottom_h)

    # ---------------------------------------------------------------------
    # REPORT (기존 유지 + 그래프 포함)
    # ---------------------------------------------------------------------
    
    def _build_report(self):
        lay = QVBoxLayout(self.tab_report)
        lay.setContentsMargins(10, 8, 10, 8)
        lay.setSpacing(8)

        top = QHBoxLayout()
        top.setSpacing(10)

        self.report_mode = QComboBox()
        self.report_mode.addItem("시간별", "hour")
        self.report_mode.addItem("일별", "day")
        self.report_mode.addItem("월별", "month")
        self.report_mode.currentIndexChanged.connect(self._on_report_mode_changed)

        self.report_inv = QComboBox()
        self.report_inv.setMinimumWidth(240)
        self.report_inv.addItem("전체 인버터(합산)", -1)
        for i, inv in enumerate(self.inv_ids):
            name = self.inv_names[i] if i < len(self.inv_names) else f"인버터{i+1}"
            self.report_inv.addItem(f"{name} (id={inv})", inv)

        self.report_from = SmartReportDateEdit()
        self.report_from.setCalendarPopup(True)
        self.report_from.setDisplayFormat("yyyy-MM-dd")
        self.report_from.setDate(QDate.currentDate().addDays(-27))
        self.report_from.setMinimumWidth(160)
        self.report_from.dateChanged.connect(lambda *_: self._on_report_mode_changed())

        self.report_to = SmartReportDateEdit()
        self.report_to.setCalendarPopup(True)
        self.report_to.setDisplayFormat("yyyy-MM-dd")
        self.report_to.setDate(QDate.currentDate())
        self.report_from.dateChanged.connect(self._on_report_dates_changed)
        self.report_to.dateChanged.connect(self._on_report_dates_changed)
        self.report_to.setMinimumWidth(160)

        self.btn_report_query = QPushButton("🔍 조회")
        self.btn_report_query.clicked.connect(self.on_report_query)

        # ✅ 저장 버튼(현재 표 내용 기준)
        self.btn_report_xlsx = QPushButton("엑셀")
        self.btn_report_csv = QPushButton("CSV")
        self.btn_report_html = QPushButton("HTML")
        self.btn_report_xlsx.clicked.connect(lambda: self._export_table_widget(self.tbl_report, "REPORT", "xlsx"))
        self.btn_report_csv.clicked.connect(lambda: self._export_table_widget(self.tbl_report, "REPORT", "csv"))
        self.btn_report_html.clicked.connect(lambda: self._export_table_widget(self.tbl_report, "REPORT", "html"))

        self.lbl_report_hint = QLabel("")
        self.lbl_report_hint.setStyleSheet("color:#cbd5e1; font-weight:900;")

        top.addWidget(QLabel("구분"))
        top.addWidget(self.report_mode)
        top.addWidget(self.report_inv)
        top.addWidget(QLabel("기간"))
        top.addWidget(self.report_from)
        top.addWidget(QLabel("~"))
        top.addWidget(self.report_to)
        top.addWidget(self.btn_report_query)
        top.addSpacing(10)
        top.addWidget(self.btn_report_xlsx)
        top.addWidget(self.btn_report_csv)
        top.addWidget(self.btn_report_html)
        top.addStretch(1)
        top.addWidget(self.lbl_report_hint)
        lay.addLayout(top)

        mid = QHBoxLayout()
        mid.setSpacing(10)

        # 좌측 패널(상단표 + 하단요약)을 위젯으로 감싸서
        # 세로 공간을 '표/하단영역'에 안정적으로 배분합니다.
        self.report_left_panel = QWidget()
        left = QVBoxLayout(self.report_left_panel)
        left.setContentsMargins(0, 0, 0, 0)
        left.setSpacing(10)

        self.tbl_report = QTableWidget()
        self._init_glass_table(self.tbl_report)
        self.tbl_report.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)

        # ✅ 상단표가 충분히 크게 보이도록 stretch를 크게 설정
        left.addWidget(self.tbl_report, 1)

        # ✅ 하단(총누적 + 요약표)도 세로로 함께 커지도록 위젯으로 감쌈
        self.report_bottom_widget = QWidget()
        self.report_bottom_widget.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
        bottom = QHBoxLayout(self.report_bottom_widget)
        bottom.setContentsMargins(0, 0, 0, 0)
        bottom.setSpacing(10)

        self.tbl_report_sum = QTableWidget()
        self._init_glass_table(self.tbl_report_sum, compact=True)
        self.tbl_report_sum.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
        self.tbl_report_sum.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.tbl_report_sum.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        bottom.addWidget(self.tbl_report_sum, 1)

        self.report_total_card = InfoCell("총 누적 발전량(MWh)", "-", big=True, name="card")
        self.report_total_card.setSizePolicy(QSizePolicy.Fixed, QSizePolicy.Expanding)
        bottom.addWidget(self.report_total_card, 0, Qt.AlignRight)

        left.addWidget(self.report_bottom_widget, 0)

        mid.addWidget(self.report_left_panel, 3)

        self.report_chart = HBarChart("발전량 그래프", "kWh")
        self.report_chart.setSizePolicy(QSizePolicy.Expanding, QSizePolicy.Expanding)
        mid.addWidget(self.report_chart, 2)

        lay.addLayout(mid)

        self._report_last_headers = []
        self._report_last_rows = []

        self._on_report_mode_changed()


    def _snap_report_dateedit_to_month(self, de: QDateEdit):
        """월 단위 선택 시 day는 항상 1일로 고정(표시는 yyyy-MM)."""
        d = de.date()
        if d.isValid() and d.day() != 1:
            de.setDate(QDate(d.year(), d.month(), 1))


    def _snap_report_dateedit_to_year(self, de: QDateEdit):
        """QDateEdit를 '연도' 단위로 스냅 (1월 1일)."""
        try:
            d = de.date()
            de.setDate(QDate(d.year(), 1, 1))
        except Exception:
            pass

    def _on_report_dates_changed(self, _qdate=None):
        """기간(from~to) 변경 시 유효 범위를 강제 (시간별/일별/월별)."""
        mode = self.report_mode.currentData() or "hour"
        d1 = self.report_from.date()
        d2 = self.report_to.date()

        if mode == "hour":
            # 시간별은 하루만 의미
            if d2 != d1:
                self.report_to.blockSignals(True)
                self.report_to.setDate(d1)
                self.report_to.blockSignals(False)

        elif mode == "day":
            # 일별: 연/월만 의미(1일로 스냅)
            self._snap_report_dateedit_to_month(self.report_from)
            self._snap_report_dateedit_to_month(self.report_to)
            d1 = self.report_from.date()
            d2 = self.report_to.date()

        elif mode == "month":
            # 월별: 연도만 의미(1/1로 스냅)
            self._snap_report_dateedit_to_year(self.report_from)
            self._snap_report_dateedit_to_year(self.report_to)
            d1 = self.report_from.date()
            d2 = self.report_to.date()

        # from <= to
        if d1 > d2:
            self.report_to.blockSignals(True)
            self.report_to.setDate(d1)
            self.report_to.blockSignals(False)

        try:
            self.btn_report_query.setEnabled(True)
        except Exception:
            pass

        self._schedule_report_layout_adjust()

    def _on_report_mode_changed(self, *_args):
        """REPORT 모드(시간별/일별/월별) 변경 시 기간 위젯/포맷을 조정."""
        mode = self.report_mode.currentData() or "hour"

        try:
            if mode == "hour":
                self.report_from.setDisplayFormat("yyyy-MM-dd")
                self.report_to.setDisplayFormat("yyyy-MM-dd")
                if hasattr(self.report_from, "set_picker_mode"):
                    self.report_from.set_picker_mode("date")
                if hasattr(self.report_to, "set_picker_mode"):
                    self.report_to.set_picker_mode("date")
                self.report_to.setEnabled(True)

            elif mode == "day":
                # 연/월만 선택
                self.report_from.setDisplayFormat("yyyy-MM")
                self.report_to.setDisplayFormat("yyyy-MM")
                if hasattr(self.report_from, "set_picker_mode"):
                    self.report_from.set_picker_mode("month")
                if hasattr(self.report_to, "set_picker_mode"):
                    self.report_to.set_picker_mode("month")
                self.report_to.setEnabled(True)
                self._snap_report_dateedit_to_month(self.report_from)
                self._snap_report_dateedit_to_month(self.report_to)

            elif mode == "month":
                # 연도만 선택
                self.report_from.setDisplayFormat("yyyy")
                self.report_to.setDisplayFormat("yyyy")
                if hasattr(self.report_from, "set_picker_mode"):
                    self.report_from.set_picker_mode("year")
                if hasattr(self.report_to, "set_picker_mode"):
                    self.report_to.set_picker_mode("year")
                self.report_to.setEnabled(True)
                self._snap_report_dateedit_to_year(self.report_from)
                self._snap_report_dateedit_to_year(self.report_to)
        except Exception:
            pass

        self._on_report_dates_changed()

    def _fill_report_sum_table(self, labels: List[str], values: List[float]):
        """REPORT 하단: 그래프 요약 표"""
        headers = ["구분", "구간", "발전량(kWh)"]

        if not values:
            labels = ["-"]
            values = [0.0]

        mx_i = max(range(len(values)), key=lambda i: values[i])
        mn_i = min(range(len(values)), key=lambda i: values[i])
        s = float(sum(values))
        av = float(s / len(values)) if values else 0.0

        rows = [
            ["최대값", labels[mx_i], f"{values[mx_i]:.2f}"],
            ["최소값", labels[mn_i], f"{values[mn_i]:.2f}"],
            ["합계", "전체", f"{s:.2f}"],
            ["평균", "전체", f"{av:.2f}"],
        ]
        self._fill_table(self.tbl_report_sum, headers, rows, no_col=0, set_item_font=False)
        # ✅ 열 폭 안정화(숨은 가로 스크롤로 인한 '오른쪽으로 밀림' 버그 방지)
        self._apply_report_sum_column_widths()
        QTimer.singleShot(0, self._apply_report_sum_column_widths)



    def _apply_report_sum_column_widths(self) -> None:
        """
        REPORT 하단(최대/최소/합계/평균) 요약표는 화면 크기에 따라 폭이 자주 바뀌므로,
        컬럼을 "균등"하게 다시 배치한다.
        """
        if not hasattr(self, "tbl_report_sum"):
            return
        tbl = self.tbl_report_sum

        # 가로 스크롤이 생기지 않도록 (보고서 하단은 한눈에 보이게)
        try:
            tbl.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
            hdr = tbl.horizontalHeader()
            hdr.setStretchLastSection(False)
            hdr.setSectionResizeMode(QHeaderView.Fixed)
        except Exception:
            pass

        # viewport 기준으로 균등 분배 (3열: 구분/구간/발전량)
        w = max(1, tbl.viewport().width())
        n = max(1, tbl.columnCount())
        each = max(int(60 * getattr(self, "_scale", 1.0)), int(w / n))

        for c in range(n):
            tbl.setColumnWidth(c, each)

        # 마지막 열이 남는 픽셀을 먹도록 보정
        if n >= 1:
            used = each * (n - 1)
            last = max(int(60 * getattr(self, "_scale", 1.0)), w - used)
            tbl.setColumnWidth(n - 1, last)
    def _stretch_table_rows_to_height(self, tbl: QTableWidget, target_h: int):
        """작은 표(요약표 등)를 target_h에 맞게 세로로 늘립니다."""
        try:
            tbl.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
            tbl.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
            if tbl.rowCount() <= 0:
                tbl.setFixedHeight(target_h)
                return

            header_h = tbl.horizontalHeader().height()
            frame = tbl.frameWidth() * 2
            hsb_h = tbl.horizontalScrollBar().sizeHint().height() if tbl.horizontalScrollBar().isVisible() else 0
            usable = max(60, target_h - header_h - frame - hsb_h)
            row_h = max(18, int(usable / max(1, tbl.rowCount())))
            for r in range(tbl.rowCount()):
                tbl.setRowHeight(r, row_h)

            # 글자도 같이 키움
            pt = int(row_h * 0.48)
            pt = max(9, min(20, pt))
            f = QFont(tbl.font()); f.setBold(True); f.setPointSize(pt); tbl.setFont(f)
            hf = QFont(tbl.horizontalHeader().font()); hf.setBold(True); hf.setPointSize(max(9, min(20, int(pt * 0.95)))); tbl.horizontalHeader().setFont(hf)

            tbl.setFixedHeight(int(header_h + (tbl.rowCount() * row_h) + frame + hsb_h))
        except Exception:
            pass


    def _tune_columns_report(self):
        tbl = self.tbl_report
        if tbl.columnCount() <= 0:
            return

        s = self._scale

        # ✅ 좌우 스크롤 없이 한 화면에 보이도록: 0/1열은 Fixed, 나머지는 Stretch
        hdr = tbl.horizontalHeader()
        try:
            hdr.setStretchLastSection(False)
            hdr.setSectionResizeMode(0, QHeaderView.Fixed)
            if tbl.columnCount() >= 2:
                hdr.setSectionResizeMode(1, QHeaderView.Fixed)
            for c in range(2, tbl.columnCount()):
                hdr.setSectionResizeMode(c, QHeaderView.Stretch)
        except Exception:
            pass

        tbl.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)

        # No (요청: 50% 축소)
        tbl.setColumnWidth(0, max(30, int(58 * s * 0.85 * 0.50)))

        # 수집시간 (요청: 약 20% 축소)
        if tbl.columnCount() >= 2:
            base = max(180, int(360 * s * 0.85))
            tbl.setColumnWidth(1, max(150, int(base * 0.80)))
    def _schedule_report_layout_adjust(self):
        if self._report_layout_pending:
            return
        self._report_layout_pending = True
        # 레이아웃이 실제 크기를 가진 뒤에 조정되도록 약간 딜레이
        QTimer.singleShot(60, self._apply_report_layout_adjust)

    def _apply_report_layout_adjust(self):
        """REPORT 탭 레이아웃: 상단표는 가능한 크게(스크롤 최소화), 하단영역은 안정적으로 고정."""
        try:
            if not hasattr(self, "tab_report") or not hasattr(self, "tbl_report"):
                return
            if not self.tab_report.isVisible():
                return
            if not hasattr(self, "report_left_panel"):
                return
            if self.report_left_panel.width() < 300 or self.report_left_panel.height() < 300:
                return

            lw = self.report_left_panel.width()
            lh = self.report_left_panel.height()
            s = self._dpi_scale()

            mode = self.report_mode.currentData() or "hour"
            if mode == "hour":
                need_rows = 24
            elif mode == "month":
                need_rows = min(35, max(12, self.tbl_report.rowCount()))
            else:
                need_rows = min(35, max(1, self.tbl_report.rowCount()))

            h_row = int(32 * s)
            h_head = int(28 * s)
            h_tbl_need = h_head + need_rows * h_row + int(8 * s)

            bottom_h = int(max(150 * s, min(220 * s, lh * 0.28)))
            tbl_h = max(int(160 * s), min(h_tbl_need, lh - bottom_h - int(10 * s)))

            self.tbl_report.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
            self.tbl_report.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)

            for r in range(self.tbl_report.rowCount()):
                self.tbl_report.setRowHeight(r, h_row)
            self.tbl_report.setFixedHeight(tbl_h)

            self.report_bottom_widget.setFixedHeight(max(int(110 * s), bottom_h))
            self.report_total_card.setFixedHeight(self.report_bottom_widget.height() - int(10 * s))

            if hasattr(self, "tbl_report_sum"):
                self.tbl_report_sum.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
                self.tbl_report_sum.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
                self.tbl_report_sum.setMinimumHeight(self.report_total_card.height())
                self.tbl_report_sum.setMaximumHeight(self.report_total_card.height())

                # ✅ 하단 요약표(최대~평균) 폭을 줄이고, 남는 폭은 총누적 셀로 확장

                # ✅ 하단 요약표(최대~평균) 폭을 넓히고, 총누적 카드는 30% 축소 + 우측 배치

                #    (최대~평균표의 모든 데이터가 잘리지 않도록 '표' 폭을 우선 확보)

                bw = max(1, self.report_bottom_widget.width())

                m = self.report_bottom_lay.contentsMargins()

                spacing = self.report_bottom_lay.spacing()

                avail_w = bw - m.left() - m.right() - spacing

                if avail_w > 0:

                    # 카드가 과도하게 넓어지지 않도록: 현재 폭 대비 30% 축소

                    base_card_w = int(avail_w * 0.55)  # 기존 대비 기준폭

                    # 텍스트가 잘리지 않도록 최소 폭 계산

                    try:

                        from PySide6.QtGui import QFontMetrics

                        fm_v = QFontMetrics(self.report_total_card.lbl_value.font())

                        fm_t = QFontMetrics(self.report_total_card.lbl_title.font())

                        need_w = max(

                            fm_v.horizontalAdvance(self.report_total_card.lbl_value.text() or "0.000"),

                            fm_t.horizontalAdvance(self.report_total_card.lbl_title.text() or "총 누적 발전량(MWh)"),

                        )

                        text_req = int(need_w + (90 * s))

                    except Exception:

                        text_req = int(260 * s)

                

                    card_w = int(base_card_w * 0.70)  # 30% 축소 (반복 호출로 더 줄지 않게 고정)

                    card_w = max(text_req, int(240 * s))

                    card_w = min(card_w, int(avail_w * 0.55))  # 상한(가로 과대 방지)

                

                    # 표 최소폭 확보 후 남은 폭을 카드에 배분

                    min_sum_w = max(int(560 * s), 420)

                    if avail_w - card_w < min_sum_w:

                        card_w = max(text_req, avail_w - min_sum_w)

                

                    sum_w = max(1, avail_w - card_w)

                

                    self.report_total_card.setFixedWidth(int(card_w))

                    self.tbl_report_sum.setFixedWidth(int(sum_w))
                self._apply_report_sum_column_widths()

                self._stretch_table_rows_to_height(self.tbl_report_sum, self.report_total_card.height())

            self._tune_columns_report()
        except Exception:
            pass

    def _calc_report_generation(self, inv_ids: List[int], ts_from: str, ts_to: str, mode: str):
        """
        REPORT 계산 (요청사항 반영)
        - 시간별: 하루 단위(05~21시)
        - 표 컬럼 추가: [시간/일자/월], 발전량(kWh), 누적 발전량(kWh), 총 누적 발전량(MWh)
        """
        scale_energy = float(self.cfg.get("energy_scale", 1.0))

        try:
            con = connect_db_ro(self.db_path)
        except Exception:
            con = None

        if not con:
            return [], [], [], "DB 연결 실패"

        # 10분 샘플(집계용) – 과도한 데이터 방지
        rows = fetch_samples_10min(con, inv_ids, ts_from, ts_to, limit=200000)

        by_inv: Dict[int, List[sqlite3.Row]] = {}
        for rr in rows:
            try:
                inv = int(rr["inv_id"])
            except Exception:
                inv = int(rr.get("inv_id", 0)) if isinstance(rr, dict) else 0
            by_inv.setdefault(inv, []).append(rr)

        def _get_total(rr) -> Optional[float]:
            try:
                v = rr["total_kwh"]
            except Exception:
                v = rr.get("total_kwh") if isinstance(rr, dict) else None
            try:
                if v is None:
                    return None
                return float(v)
            except Exception:
                return None

        # ---------------- hour: day + hour ----------------
        if mode == "hour":
            day_iso = str(ts_from)[:10]

            # 표: 00~23(24행). 그래프/요약은 05~21 유지(야간 0 구간 과밀 방지).
            table_hours = list(range(0, 24))
            chart_hours = list(range(5, 22))  # 05~21

            prod = {h: 0.0 for h in table_hours}      # 시간별 발전량(kWh)
            end_sum = {h: 0.0 for h in table_hours}   # 시간 종료 시점 누적(kWh) 합산
            end_has = {h: False for h in table_hours}

            for inv, lst in by_inv.items():
                mn: Dict[int, Optional[float]] = {h: None for h in table_hours}
                mx: Dict[int, Optional[float]] = {h: None for h in table_hours}
                end_by_hour: Dict[int, Optional[float]] = {h: None for h in table_hours}

                for rr in lst:
                    ts = str(rr["ts"])
                    if not ts.startswith(day_iso) or len(ts) < 13:
                        continue
                    h = int(ts[11:13])
                    if h not in prod:
                        continue

                    tot = _get_total(rr)
                    if tot is None:
                        continue

                    mn[h] = tot if mn[h] is None else min(mn[h], tot)
                    mx[h] = tot if mx[h] is None else max(mx[h], tot)
                    end_by_hour[h] = tot if end_by_hour[h] is None else max(end_by_hour[h], tot)

                for h in table_hours:
                    if mn[h] is not None and mx[h] is not None:
                        prod[h] += max(0.0, (mx[h] - mn[h]) * self.scale_energy)
                    if end_by_hour[h] is not None:
                        end_sum[h] += float(end_by_hour[h]) * self.scale_energy
                        end_has[h] = True

            # 테이블: 시간별 발전량, 시간별 누적 발전량, 총 누적 발전량
            table_rows: List[List[Any]] = []
            cum = 0.0
            for i, h in enumerate(table_hours):
                kwh = float(prod.get(h, 0.0))
                cum += kwh
                tot_mwh = (end_sum[h] / 1000.0) if end_has.get(h, False) else None
                table_rows.append([
                    i + 1,
                    f"{day_iso} {h:02d}시",
                    f"{kwh:.2f}",
                    f"{cum:.2f}",
                    f"{tot_mwh:.3f}" if tot_mwh is not None else "-",
                ])

            chart_labels = [f"{h:02d}시" for h in chart_hours]
            chart_values = [float(prod.get(h, 0.0)) for h in chart_hours]
            return table_rows, chart_labels, chart_values, f"{day_iso} (시간별)"

# ---------------- day: date ----------------
        d1 = date.fromisoformat(str(ts_from)[:10])
        d2 = date.fromisoformat(str(ts_to)[:10])

        if mode == "day":
            days = []
            cur = d1
            while cur <= d2:
                days.append(cur.isoformat())
                cur += timedelta(days=1)

            prod = {d: 0.0 for d in days}
            end_sum = {d: 0.0 for d in days}
            end_has = {d: False for d in days}

            for inv, lst in by_inv.items():
                mn: Dict[str, Optional[float]] = {}
                mx: Dict[str, Optional[float]] = {}

                for rr in lst:
                    ts = str(rr["ts"]) if not isinstance(rr, dict) else str(rr.get("ts", ""))
                    d = ts[:10]
                    if d not in prod:
                        continue
                    t = _get_total(rr)
                    if t is None:
                        continue
                    if d not in mn or mn[d] is None or t < mn[d]:
                        mn[d] = t
                    if d not in mx or mx[d] is None or t > mx[d]:
                        mx[d] = t

                for d in prod.keys():
                    if d not in mn or d not in mx or mn[d] is None or mx[d] is None:
                        continue
                    if mx[d] < mn[d]:
                        continue
                    prod[d] += (mx[d] - mn[d]) * scale_energy
                    end_sum[d] += mx[d] * scale_energy
                    end_has[d] = True

            chart_labels = days
            chart_values = [float(prod[d]) for d in days]

            table_rows = []
            cum = 0.0
            for i, d in enumerate(days):
                kwh = float(prod[d])
                cum += kwh
                mwh = (end_sum[d] / 1000.0) if end_has[d] else None
                table_rows.append([i + 1, d, f"{kwh:.2f}", f"{cum:.2f}", "-" if mwh is None else f"{mwh:.3f}"])

            hint = f"{d1.isoformat()} ~ {d2.isoformat()} (일별)"
            return table_rows, chart_labels, chart_values, hint

        # ---------------- month: yyyy-mm ----------------
        # month list between d1 and d2
        months = []
        cur = date(d1.year, d1.month, 1)
        end = date(d2.year, d2.month, 1)
        while cur <= end:
            months.append(cur.strftime("%Y-%m"))
            # next month
            nxt = (cur.replace(day=28) + timedelta(days=4)).replace(day=1)
            cur = nxt

        prod = {m: 0.0 for m in months}
        end_sum = {m: 0.0 for m in months}
        end_has = {m: False for m in months}

        for inv, lst in by_inv.items():
            mn: Dict[str, Optional[float]] = {}
            mx: Dict[str, Optional[float]] = {}

            for rr in lst:
                ts = str(rr["ts"]) if not isinstance(rr, dict) else str(rr.get("ts", ""))
                m = ts[:7]
                if m not in prod:
                    continue
                t = _get_total(rr)
                if t is None:
                    continue
                if m not in mn or mn[m] is None or t < mn[m]:
                    mn[m] = t
                if m not in mx or mx[m] is None or t > mx[m]:
                    mx[m] = t

            for m in prod.keys():
                if m not in mn or m not in mx or mn[m] is None or mx[m] is None:
                    continue
                if mx[m] < mn[m]:
                    continue
                prod[m] += (mx[m] - mn[m]) * scale_energy
                end_sum[m] += mx[m] * scale_energy
                end_has[m] = True

        chart_labels = months
        chart_values = [float(prod[m]) for m in months]

        table_rows = []
        cum = 0.0
        for i, m in enumerate(months):
            kwh = float(prod[m])
            cum += kwh
            mwh = (end_sum[m] / 1000.0) if end_has[m] else None
            table_rows.append([i + 1, m, f"{kwh:.2f}", f"{cum:.2f}", "-" if mwh is None else f"{mwh:.3f}"])

        hint = f"{d1.strftime('%Y-%m')} ~ {d2.strftime('%Y-%m')} (월별)"
        return table_rows, chart_labels, chart_values, hint


    def on_report_query(self):
        try:
            mode = str(self.report_mode.currentData())
            inv_sel = int(self.report_inv.currentData())
            inv_ids = self.inv_ids[:] if inv_sel == -1 else [inv_sel]

            d1 = self.report_from.date().toPython()
            d2 = self.report_to.date().toPython()

            # 역전 방지
            if d2 < d1:
                d1, d2 = d2, d1
                self.report_from.setDate(QDate(d1.year, d1.month, d1.day))
                self.report_to.setDate(QDate(d2.year, d2.month, d2.day))

            # ✅ 시간별 조회: 하루 단위로만(요청사항)
            if mode == "hour":
                d2 = d1
                self.report_to.setDate(self.report_from.date())

            elif mode in ("month", "day"):
                # ✅ 월별: 월 전체 범위로 확장(1일 ~ 말일)
                d1 = date(d1.year, d1.month, 1)
                last = calendar.monthrange(d2.year, d2.month)[1]
                d2 = date(d2.year, d2.month, last)

            ts_from = f"{d1.isoformat()} 00:00:00"
            ts_to = f"{d2.isoformat()} 23:59:59"

            table_rows, labels, values, hint = self._calc_report_generation(inv_ids, ts_from, ts_to, mode)
            self.lbl_report_hint.setText(hint)

            if mode == "hour":
                headers = ["No", "수집시간", "시간별 발전량(kWh)", "시간별 누적 발전량(kWh)", "총 누적 발전량(MWh)"]
            elif mode == "day":
                headers = ["No", "일자", "일별 발전량(kWh)", "기간 누적 발전량(kWh)", "총 누적 발전량(MWh)"]
            else:
                headers = ["No", "월", "월별 발전량(kWh)", "기간 누적 발전량(kWh)", "총 누적 발전량(MWh)"]

            self._fill_table(self.tbl_report, headers, table_rows, no_col=0, set_item_font=False)

            # 우측 그래프
            self.report_chart.update_hbars(labels, values)

            # ✅ 하단 그래프 요약 표
            self._fill_report_sum_table(labels, values)

            # ✅ 총누적(MWh): 최신 total_kwh 합산
            scale_energy = float(self.cfg.get("energy_scale", 1.0))
            total_kwh_sum = 0.0
            con = connect_db_ro(self.db_path)
            try:
                for inv in inv_ids:
                    try:
                        rr = self._fetch_latest_inv(con, inv)
                        if rr is None:
                            continue
                        v = rr["total_kwh"]
                        if v is None:
                            continue
                        total_kwh_sum += float(v)
                    except Exception:
                        continue
            finally:
                try:
                    con.close()
                except Exception:
                    pass

            total_mwh = (total_kwh_sum * scale_energy) / 1000.0
            self.report_total_card.set_value(f"{total_mwh:.3f}")

            self._tune_columns_report()
            self._schedule_report_layout_adjust()

        except Exception as e:
            QMessageBox.warning(self, "REPORT 조회 오류", str(e))

# ---------------------------------------------------------------------
    # SETUP (기존 유지)
    # ---------------------------------------------------------------------
    def _build_setup(self):
        lay = QVBoxLayout(self.tab_setup)
        lay.setContentsMargins(10, 10, 10, 10)
        lay.setSpacing(10)

        self.setup_tabs = QTabWidget()
        lay.addWidget(self.setup_tabs, 1)

        self.setup_inv_tab = QWidget()
        self.setup_sensor_tab = QWidget()
        self.setup_basic_tab = QWidget()

        self.setup_tabs.addTab(self.setup_inv_tab, "인버터")
        self.setup_tabs.addTab(self.setup_sensor_tab, "환경센서")
        self.setup_tabs.addTab(self.setup_basic_tab, "기본설정")

        self._build_setup_inverter()
        self._build_setup_sensor()
        self._build_setup_basic()

    def _build_setup_inverter(self):
        lay = QVBoxLayout(self.setup_inv_tab)
        lay.setContentsMargins(10, 10, 10, 10)
        lay.setSpacing(10)

        form = QHBoxLayout()
        form.setSpacing(10)

        self.inp_inv_id = QSpinBox(); self.inp_inv_id.setRange(1, 50); self.inp_inv_id.setValue(1)
        self.inp_inv_name = QLineEdit(); self.inp_inv_name.setPlaceholderText("인버터명 (예: 인버터1)")
        self.inp_inv_maker = QComboBox(); self.inp_inv_maker.addItems(["DIK", "EKOS", "DASS"])
        self.inp_inv_module = QLineEdit(); self.inp_inv_module.setPlaceholderText("모듈용량(kW) 예: 3.7")
        self.inp_inv_port = QComboBox(); self.inp_inv_port.addItems([f"COM{i}" for i in range(1, 11)])

        self.btn_inv_save = QPushButton("저장")
        self.btn_inv_save.clicked.connect(self._setup_save_inverter)

        form.addWidget(QLabel("인버터ID"))
        form.addWidget(self.inp_inv_id)
        form.addWidget(QLabel("인버터명"))
        form.addWidget(self.inp_inv_name, 2)
        form.addWidget(QLabel("제조사"))
        form.addWidget(self.inp_inv_maker)
        form.addWidget(QLabel("모듈용량(kW)"))
        form.addWidget(self.inp_inv_module)
        form.addWidget(QLabel("통신포트"))
        form.addWidget(self.inp_inv_port)
        form.addWidget(self.btn_inv_save)

        lay.addLayout(form)

        self.tbl_setup_inv = QTableWidget()
        self._init_glass_table(self.tbl_setup_inv, compact=True)
        self.tbl_setup_inv.setColumnCount(6)
        self.tbl_setup_inv.setHorizontalHeaderLabels(["저장일자", "인버터ID", "인버터명", "제조사", "모듈용량(kW)", "포트"])
        self.tbl_setup_inv.horizontalHeader().setSectionResizeMode(QHeaderView.Stretch)
        lay.addWidget(self.tbl_setup_inv, 1)

        self._refresh_setup_inv_table()

    def _refresh_setup_inv_table(self):
        rows = self.cfg.get("setup_inverters", [])
        self.tbl_setup_inv.setRowCount(len(rows))
        for r, it in enumerate(rows):
            vals = [
                it.get("saved_at", ""),
                str(it.get("inv_id", "")),
                it.get("inv_name", ""),
                it.get("maker", ""),
                str(it.get("module_kw", "")),
                it.get("port", ""),
            ]
            for c, v in enumerate(vals):
                item = QTableWidgetItem(v)
                item.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
                f = QFont(); f.setBold(True); item.setFont(f)
                self.tbl_setup_inv.setItem(r, c, item)

    def _setup_save_inverter(self):
        inv_id = int(self.inp_inv_id.value())
        inv_name = (self.inp_inv_name.text() or f"인버터{inv_id}").strip()
        maker = str(self.inp_inv_maker.currentText())
        port = str(self.inp_inv_port.currentText())
        try:
            module_kw = float((self.inp_inv_module.text() or "0").strip())
        except Exception:
            module_kw = 0.0

        now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        rows = self.cfg.get("setup_inverters", [])

        # 같은 inv_id 있으면 갱신
        updated = False
        for it in rows:
            if int(it.get("inv_id", -1)) == inv_id:
                it.update({"inv_id": inv_id, "inv_name": inv_name, "maker": maker, "module_kw": module_kw, "port": port, "saved_at": now})
                updated = True
                break
        if not updated:
            rows.append({"inv_id": inv_id, "inv_name": inv_name, "maker": maker, "module_kw": module_kw, "port": port, "saved_at": now})

        # config의 inverter_ids/names도 동기화(사용자 편의)
        # (ID/이름만 유지, 제조사/포트는 setup에 저장)
        ids = sorted({int(x) for x in self.cfg.get("inverter_ids", [])} | {inv_id})
        names_map = {int(i): n for i, n in zip(self.cfg.get("inverter_ids", ids), self.cfg.get("inverter_names", [f"인버터{i}" for i in ids]))}
        names_map[inv_id] = inv_name
        self.cfg["inverter_ids"] = ids
        self.cfg["inverter_names"] = [names_map[i] for i in ids]
        self.cfg["setup_inverters"] = rows

        save_cfg(self.cfg)

        # 런타임 반영: 콤보 갱신
        self._reload_inverter_lists_from_cfg()

        self._refresh_setup_inv_table()
        QMessageBox.information(self, "저장", "인버터 설정을 저장했습니다.")

    def _reload_inverter_lists_from_cfg(self):
        self.inv_ids = [int(x) for x in self.cfg.get("inverter_ids", [1])]
        self.inv_names = list(self.cfg.get("inverter_names", [f"인버터{i+1}" for i in range(len(self.inv_ids))]))

        # MAIN/DATA/SEARCH/ALARM/REPORT 인버터 콤보 갱신
        # DATA
        self.data_inv.blockSignals(True)
        self.data_inv.clear()
        for inv_id, name in zip(self.inv_ids, self.inv_names):
            self.data_inv.addItem(f"{name} (id={inv_id})", inv_id)
        self.data_inv.blockSignals(False)

        # SEARCH
        self.search_inv.blockSignals(True)
        self.search_inv.clear()
        self.search_inv.addItem("전체 인버터", -1)
        for inv_id, name in zip(self.inv_ids, self.inv_names):
            self.search_inv.addItem(f"{name} (id={inv_id})", inv_id)
        self.search_inv.blockSignals(False)

        # ALARM
        self.alarm_inv.blockSignals(True)
        self.alarm_inv.clear()
        self.alarm_inv.addItem("전체 인버터", -1)
        for inv_id, name in zip(self.inv_ids, self.inv_names):
            self.alarm_inv.addItem(f"{name} (id={inv_id})", inv_id)
        self.alarm_inv.blockSignals(False)

        # REPORT
        self.report_inv.blockSignals(True)
        self.report_inv.clear()
        self.report_inv.addItem("전체 인버터(합산)", -1)
        for inv_id, name in zip(self.inv_ids, self.inv_names):
            self.report_inv.addItem(f"{name} (id={inv_id})", inv_id)
        self.report_inv.blockSignals(False)

        # MAIN 즉시 반영
        self.refresh_main_data()

    def _build_setup_sensor(self):
        lay = QVBoxLayout(self.setup_sensor_tab)
        lay.setContentsMargins(10, 10, 10, 10)
        lay.setSpacing(10)

        s = self.cfg.get("setup_sensors", {})
        tilt_id = int(s.get("tilt_id", 1))
        hori_id = int(s.get("hori_id", 2))
        maker = str(s.get("maker", "MRT"))
        port = str(s.get("port", "COM1"))

        form = QHBoxLayout()
        form.setSpacing(10)

        self.lbl_tilt_id = QLabel(f"경사일사량 ID: {tilt_id} (고정)")
        self.lbl_hori_id = QLabel(f"수평일사량 ID: {hori_id} (고정)")
        self.lbl_sensor_maker = QLabel(f"제조사: {maker} (고정)")

        self.inp_sensor_port = QComboBox()
        self.inp_sensor_port.addItems([f"COM{i}" for i in range(1, 11)])
        if port in [f"COM{i}" for i in range(1, 11)]:
            self.inp_sensor_port.setCurrentText(port)

        self.btn_sensor_save = QPushButton("저장")
        self.btn_sensor_save.clicked.connect(self._setup_save_sensor)

        form.addWidget(self.lbl_tilt_id)
        form.addWidget(self.lbl_hori_id)
        form.addWidget(self.lbl_sensor_maker)
        form.addStretch(1)
        form.addWidget(QLabel("통신포트"))
        form.addWidget(self.inp_sensor_port)
        form.addWidget(self.btn_sensor_save)

        lay.addLayout(form)

        self.tbl_setup_sensor = QTableWidget()
        self._init_glass_table(self.tbl_setup_sensor, compact=True)
        self.tbl_setup_sensor.setColumnCount(5)
        self.tbl_setup_sensor.setHorizontalHeaderLabels(["저장일자", "경사 ID", "수평 ID", "제조사", "포트"])
        self.tbl_setup_sensor.horizontalHeader().setSectionResizeMode(QHeaderView.Stretch)
        lay.addWidget(self.tbl_setup_sensor, 1)

        self._refresh_setup_sensor_table()

    def _refresh_setup_sensor_table(self):
        s = self.cfg.get("setup_sensors", {})
        self.tbl_setup_sensor.setRowCount(1)
        vals = [
            s.get("saved_at", ""),
            str(s.get("tilt_id", 1)),
            str(s.get("hori_id", 2)),
            str(s.get("maker", "MRT")),
            str(s.get("port", "COM1")),
        ]
        for c, v in enumerate(vals):
            item = QTableWidgetItem(v)
            item.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
            f = QFont(); f.setBold(True); item.setFont(f)
            self.tbl_setup_sensor.setItem(0, c, item)

    def _setup_save_sensor(self):
        s = self.cfg.get("setup_sensors", {})
        s["port"] = str(self.inp_sensor_port.currentText())
        s["saved_at"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        self.cfg["setup_sensors"] = s
        save_cfg(self.cfg)
        self._refresh_setup_sensor_table()
        QMessageBox.information(self, "저장", "환경센서 설정을 저장했습니다.")

    def _build_setup_basic(self):
        lay = QVBoxLayout(self.setup_basic_tab)
        lay.setContentsMargins(10, 10, 10, 10)
        lay.setSpacing(10)

        b = self.cfg.get("setup_basic", {})

        grid = QGridLayout()
        grid.setHorizontalSpacing(10)
        grid.setVerticalSpacing(10)

        self.inp_site_name = QLineEdit(b.get("site_name", self.cfg.get("site_name", "REMS LOCAL")))
        self.inp_capacity = QLineEdit(str(b.get("capacity_kw", self.cfg.get("capacity_kw", 3.7))))
        self.inp_expected = QLineEdit(str(b.get("expected_kw", b.get("capacity_kw", 3.7))))
        self.inp_module_w = QLineEdit(str(b.get("module_rated_w", 550)))
        self.inp_install_date = QDateEdit()
        self.inp_install_date.setCalendarPopup(True)
        self.inp_install_date.setDisplayFormat("yyyy-MM-dd")
        if b.get("install_date"):
            try:
                self.inp_install_date.setDate(QDate.fromString(b["install_date"], "yyyy-MM-dd"))
            except Exception:
                self.inp_install_date.setDate(QDate.currentDate())
        else:
            self.inp_install_date.setDate(QDate.currentDate())

        self.inp_diag_min = QSpinBox()
        self.inp_diag_min.setRange(1, 1440)
        self.inp_diag_min.setValue(int(b.get("diagnosis_min", 10) or 10))

        self.inp_logo_path = QLineEdit(str(b.get("logo_path", self.cfg.get("logo_path", ""))))
        self.btn_logo_pick = QPushButton("로고 선택")
        self.btn_logo_pick.clicked.connect(self._pick_logo)

        self.btn_basic_save = QPushButton("저장")
        self.btn_basic_save.clicked.connect(self._setup_save_basic)

        r = 0
        grid.addWidget(QLabel("발전소명"), r, 0); grid.addWidget(self.inp_site_name, r, 1); r += 1
        grid.addWidget(QLabel("발전소 용량(kW)"), r, 0); grid.addWidget(self.inp_capacity, r, 1); r += 1
        grid.addWidget(QLabel("설치시 생산량(kW)"), r, 0); grid.addWidget(self.inp_expected, r, 1); r += 1
        grid.addWidget(QLabel("모듈 정격(W)"), r, 0); grid.addWidget(self.inp_module_w, r, 1); r += 1
        grid.addWidget(QLabel("설치일자"), r, 0); grid.addWidget(self.inp_install_date, r, 1); r += 1
        grid.addWidget(QLabel("진단 주기(분)"), r, 0); grid.addWidget(self.inp_diag_min, r, 1); r += 1
        grid.addWidget(QLabel("화면 로고"), r, 0)
        hl = QHBoxLayout()
        hl.addWidget(self.inp_logo_path, 1)
        hl.addWidget(self.btn_logo_pick)
        grid.addLayout(hl, r, 1); r += 1

        lay.addLayout(grid)
        lay.addWidget(self.btn_basic_save, 0, Qt.AlignLeft)

        self.tbl_setup_basic = QTableWidget()
        self._init_glass_table(self.tbl_setup_basic, compact=True)
        self.tbl_setup_basic.setColumnCount(7)
        self.tbl_setup_basic.setHorizontalHeaderLabels(["저장일자", "발전소명", "용량(kW)", "설치생산(kW)", "모듈정격(W)", "설치일자", "진단주기(분)"])
        self.tbl_setup_basic.horizontalHeader().setSectionResizeMode(QHeaderView.Stretch)
        lay.addWidget(self.tbl_setup_basic, 1)

        self._refresh_setup_basic_table()

    def _refresh_setup_basic_table(self):
        b = self.cfg.get("setup_basic", {})
        self.tbl_setup_basic.setRowCount(1)
        vals = [
            b.get("saved_at", ""),
            str(b.get("site_name", "")),
            str(b.get("capacity_kw", "")),
            str(b.get("expected_kw", "")),
            str(b.get("module_rated_w", "")),
            str(b.get("install_date", "")),
            str(b.get("diagnosis_min", "")),
        ]
        for c, v in enumerate(vals):
            item = QTableWidgetItem(v)
            item.setTextAlignment(Qt.AlignCenter | Qt.AlignVCenter)
            f = QFont(); f.setBold(True); item.setFont(f)
            self.tbl_setup_basic.setItem(0, c, item)

    def _pick_logo(self):
        fn, _ = QFileDialog.getOpenFileName(self, "로고 이미지 선택", APP_DIR, "Images (*.png *.jpg *.jpeg *.bmp)")
        if fn:
            # config 기준 상대경로 저장 권장
            try:
                rel = os.path.relpath(fn, APP_DIR)
                self.inp_logo_path.setText(rel)
            except Exception:
                self.inp_logo_path.setText(fn)

    def _setup_save_basic(self):
        b = self.cfg.get("setup_basic", {})
        b["site_name"] = (self.inp_site_name.text() or "REMS LOCAL").strip()
        try:
            b["capacity_kw"] = float(self.inp_capacity.text().strip())
        except Exception:
            b["capacity_kw"] = float(self.cfg.get("capacity_kw", 3.7) or 3.7)
        try:
            b["expected_kw"] = float(self.inp_expected.text().strip())
        except Exception:
            b["expected_kw"] = b["capacity_kw"]
        try:
            b["module_rated_w"] = int(float(self.inp_module_w.text().strip()))
        except Exception:
            b["module_rated_w"] = int(self.cfg.get("module_rated_w", 550) or 550)

        b["install_date"] = self.inp_install_date.date().toString("yyyy-MM-dd")
        b["diagnosis_min"] = int(self.inp_diag_min.value())
        b["logo_path"] = (self.inp_logo_path.text() or "").strip()
        b["saved_at"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")

        # 상위 config 키도 동기화
        self.cfg["setup_basic"] = b
        self.cfg["site_name"] = b["site_name"]
        self.cfg["capacity_kw"] = b["capacity_kw"]
        self.cfg["logo_path"] = b["logo_path"]

        save_cfg(self.cfg)

        # 화면 반영
        self.lbl_site.setText(self.cfg.get("site_name", "REMS LOCAL"))
        self._load_logo_0127()
        self.d_cap.set_value(f"{float(self.cfg.get('capacity_kw', 3.7) or 3.7):.1f}")

        self._refresh_setup_basic_table()
        QMessageBox.information(self, "저장", "기본설정을 저장했습니다.")


def main():
    app = QApplication(sys.argv)
    w = MainWindow()
    w.resize(1400, 820)
    w.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()