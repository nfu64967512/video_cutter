"""影片串接／合成工具（簡化版的剪輯軟體介面）。
上方畫布：拖影片框調整位置，拖右下角調整大小。下方時間軸：拖色塊對齊時間，拖色塊左右邊緣修剪頭尾。
匯出：依時間軸與版面合成（重新編碼，可用 GPU）。無損串接：規格相同的影片照軌道順序直接拼接，不重新編碼。
把影片檔拖到這個程式的圖示上會直接加入。
自我檢查：python video_concat.pyw --selftest      介面檢查：python video_concat.pyw --guitest
"""
import base64
import glob
import json
import math
import os
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
from dataclasses import dataclass, replace
from datetime import datetime
from fractions import Fraction
from tkinter import filedialog, messagebox, ttk

NO_WINDOW = subprocess.CREATE_NO_WINDOW  # 不要閃出 ffmpeg 的黑色主控台視窗
MODE = {True: "無損拼接", "compose": "合成"}
QUALITY = {"高": 18, "中": 23, "低": 28}
ENCODERS = {  # 編碼器 → 依畫質數值產生參數；前三個用 GPU
    "h264_nvenc": lambda q: ["-c:v", "h264_nvenc", "-preset", "p5", "-rc", "vbr", "-cq", str(q), "-b:v", "0"],
    "h264_qsv": lambda q: ["-c:v", "h264_qsv", "-global_quality", str(q)],
    "h264_amf": lambda q: ["-c:v", "h264_amf", "-rc", "cqp", "-qp_i", str(q), "-qp_p", str(q)],
    "libx264": lambda q: ["-c:v", "libx264", "-preset", "veryfast", "-crf", str(q)],
}
AUDIO = ["-c:a", "aac", "-b:a", "192k"]
THUMB = (64, 36)  # 時間軸上縮圖的 (寬, 高)
_proc = None  # 執行中的匯出／預覽用 ffmpeg，關視窗時用來中止


def find_tool(name):
    # winget 剛裝完時，已開啟的程式 PATH 還沒更新，所以也直接找 winget 的安裝位置
    hits = glob.glob(os.path.expandvars(
        rf"%LOCALAPPDATA%\Microsoft\WinGet\Packages\Gyan.FFmpeg*\*\bin\{name}.exe"))
    return shutil.which(name) or (hits[0] if hits else None)


FFMPEG, FFPROBE, FFPLAY = (find_tool(n) for n in ("ffmpeg", "ffprobe", "ffplay"))


def quiet(cmd):
    """執行指令並收集輸出，不跳視窗。"""
    return subprocess.run(cmd, capture_output=True, stdin=subprocess.DEVNULL, creationflags=NO_WINDOW)


def probe(path):
    """回傳 (各串流規格, 長度秒數)。"""
    r = quiet([FFPROBE, "-v", "error", "-show_streams", "-show_format", "-of", "json", path])
    if r.returncode:
        raise RuntimeError(f"無法讀取影片：{path}\n{r.stderr.decode('utf-8', 'replace')}")
    info = json.loads(r.stdout)
    keys = ("codec_type", "codec_name", "width", "height", "pix_fmt", "r_frame_rate", "sample_rate", "channels")
    # 最後一欄是旋轉角度：手機直拍的影片是用旋轉標記記錄方向
    spec = [tuple(s.get(k) for k in keys)
            + (next((sd["rotation"] for sd in s.get("side_data_list", []) if "rotation" in sd), 0),)
            for s in info["streams"] if s.get("codec_type") in ("video", "audio")]
    return spec, float(info["format"].get("duration", 0))


def has_audio(spec):
    return any(s[0] == "audio" for s in spec)


def target(spec):
    """這支影片顯示時的 (寬, 高, 幀率)。"""
    v = next(s for s in spec if s[0] == "video")
    w, h, fps = v[2] // 2 * 2, v[3] // 2 * 2, v[5]  # 編碼器需要偶數寬高
    if v[8] % 180:  # 手機直拍：ffmpeg 解碼時會自動轉正，所以寬高要對調
        w, h = h, w
    num, den = map(int, fps.split("/"))
    if not den or num / den > 120:  # 手機可變幀率影片有時會回報 90000/1 這種假幀率
        fps = "30"
    return w, h, fps


def frame_png(path, t, w, h):
    """擷取第 t 秒的畫面，等比例縮進 w×h 並補黑邊，回傳 PNG 位元組；沒有畫面時回傳 b""。"""
    vf = f"scale={w}:{h}:force_original_aspect_ratio=decrease,pad={w}:{h}:(ow-iw)/2:(oh-ih)/2"
    return quiet([FFMPEG, "-v", "error", "-ss", f"{t:.3f}", "-i", path, "-frames:v", "1", "-vf", vf,
                  "-pix_fmt", "rgb24", "-f", "image2pipe", "-c:v", "png", "-"]).stdout


def parse_time(text):
    """「90」「12.5」或「1:30」→ 秒數；空白當成 0。"""
    secs = sum(float(x) * 60 ** i for i, x in enumerate(reversed((text.strip() or "0").split(":"))))
    if not secs >= 0:  # 負數與 NaN 都擋掉
        raise ValueError(text)
    return secs


def parse_size(text):
    """「1920x1080」→ (1920, 1080)，寬高取成偶數；格式不對或太離譜回傳 None。"""
    m = re.fullmatch(r"\s*(\d{2,5})\s*[xX×*]\s*(\d{2,5})\s*", text)
    size = tuple(int(v) // 2 * 2 for v in m.groups()) if m else (0, 0)
    return size if min(size) >= 16 and max(size) <= 8192 else None


def fmt(t):
    return f"{int(t // 60)}:{t % 60:04.1f}"


def check_out(out, files):
    same = lambda p: os.path.normcase(os.path.abspath(p))
    if out and same(out) in map(same, files):  # ffmpeg -y 會直接蓋掉來源檔
        raise RuntimeError("輸出檔不能和來源影片是同一個檔案")


def detect_gpu():
    """實際試編一小段，回傳 (這台電腦能用的 GPU 編碼器或 None, 要給使用者看的提示或 "")。
    獨立顯示卡（NVIDIA、AMD）優先於內顯（Intel）。"""
    hint = ""
    for enc in ("h264_nvenc", "h264_amf", "h264_qsv"):
        r = quiet([FFMPEG, "-v", "error", "-f", "lavfi", "-i", "color=s=256x256:d=0.1",
                   *ENCODERS[enc](23), "-f", "null", "-"])
        if r.returncode == 0:
            return enc, hint
        m = re.search(rb"minimum required Nvidia driver for nvenc is ([\d.]+)", r.stderr)
        if m:  # 有 NVIDIA 顯示卡，只是驅動比這版 ffmpeg 要求的舊
            hint = f"NVIDIA 顯示卡的驅動程式太舊，更新到 {m.group(1).decode()} 以上才能用它編碼。"
    return None, hint


def preview_ffmpeg(args):
    """成品預覽：用和匯出完全相同的參數處理，但不寫檔，直接送進播放器播放。"""
    global _proc
    # shortcut: 透過管線播放，只能從頭播、不能跳轉；需要跳轉時再改成先輸出到暫存檔
    with tempfile.TemporaryFile() as err:
        _proc = enc = subprocess.Popen([FFMPEG, "-v", "error", *args, "-f", "matroska", "-"],
                                       stdout=subprocess.PIPE, stderr=err,
                                       stdin=subprocess.DEVNULL, creationflags=NO_WINDOW)
        play = subprocess.Popen([FFPLAY, "-v", "error", "-autoexit", "-y", "540", "-window_title", "成品預覽", "-"],
                                stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                creationflags=NO_WINDOW)
        sent, closed = 0, False
        try:
            while chunk := enc.stdout.read1(1 << 16):
                play.stdin.write(chunk)
                sent += len(chunk)
            play.stdin.close()
        except OSError:  # 使用者把播放器關掉了，不算錯誤
            closed = True
        enc.kill()
        enc.wait()
        if not sent and not closed:  # ffmpeg 一點資料都沒送出就結束，才是真的失敗
            play.kill()
            err.seek(0)
            raise RuntimeError(err.read().decode("utf-8", "replace")[-2000:] or "ffmpeg 執行失敗")
        play.wait()


def run_ffmpeg(args, out, total, report):
    """執行 ffmpeg，過程中用 report(0~1) 回報進度；失敗時丟出含 ffmpeg 錯誤訊息的 RuntimeError。
    out 是 None 時改成成品預覽。"""
    global _proc
    if out is None:
        return preview_ffmpeg(args)
    cmd = [FFMPEG, "-y", "-v", "error", "-nostats", "-progress", "pipe:1", *args, out]
    # shortcut: 合成時所有來源都放在同一行指令，Windows 上限約 32k 字元（約 100 支影片）；
    # 真的碰到再改成分段合成後無損拼接
    if sum(len(a) + 3 for a in cmd) > 32000:
        raise RuntimeError("影片數量太多，請分批處理")
    with tempfile.TemporaryFile() as err:  # stderr 寫檔，避免管線塞滿卡死
        _proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=err,
                                 stdin=subprocess.DEVNULL, creationflags=NO_WINDOW)
        for line in _proc.stdout:
            if line.startswith(b"out_time_us=") and total:
                try:
                    report(min(int(line[12:]) / 1e6 / total, 1))
                except ValueError:  # 一開始會是 out_time_us=N/A
                    pass
        if _proc.wait():
            err.seek(0)
            raise RuntimeError(err.read().decode("utf-8", "replace")[-2000:] or "ffmpeg 執行失敗")


def concat(files, out, on_progress=lambda frac, mode: None):
    """把規格相同的 files 依序無損拼接成 out（不重新編碼）；out=None 時改成預覽。"""
    check_out(out, files)
    probed = [probe(f) for f in files]
    if any(spec != probed[0][0] for spec, _ in probed):
        raise RuntimeError("這些影片的規格不同（解析度、幀率或編碼），不能無損串接。\n"
                           "請改用「匯出…」：時間軸預設就是依序串接，會重新編碼成同一種規格。")
    on_progress(0, True)
    with tempfile.TemporaryDirectory() as tmp:
        lst = os.path.join(tmp, "list.txt")
        with open(lst, "w", encoding="utf-8") as fh:
            # 要寫絕對路徑：清單裡的相對路徑會被當成相對於清單檔所在資料夾
            fh.writelines("file '%s'\n" % os.path.abspath(f).replace("'", "'\\''") for f in files)
        run_ffmpeg(["-f", "concat", "-safe", "0", "-i", lst, "-map", "0:v", "-map", "0:a?", "-c", "copy"],
                   out, sum(dur for _, dur in probed), lambda frac: on_progress(frac, True))
    return True


@dataclass(eq=False)
class Clip:
    path: str
    dur: float            # 原始影片長度（秒）
    src_w: int            # 顯示時的寬高（已考慮手機直拍的旋轉）
    src_h: int
    fps: float
    audio: bool           # 有沒有聲音
    start: float = 0.0    # 在時間軸上從第幾秒開始出現
    trim: float = 0.0     # 開頭剪掉幾秒
    length: float = 0.0   # 使用的長度（秒）
    x: float = 0.0        # x、y、w 是相對於輸出畫面的比例；高度由寬高比決定，所以畫面不會變形
    y: float = 0.0
    w: float = 1.0
    mute: bool = False
    shot: float = None    # 開始拍攝的時間（時鐘秒數），讀不到就是 None

    @property
    def end(self):
        return self.start + self.length

    @property
    def aspect(self):
        return self.src_w / self.src_h


def load_clip(path):
    spec, dur = probe(path)
    try:
        w, h, fps = target(spec)
    except StopIteration:
        raise RuntimeError(f"這個檔案沒有影像：{path}") from None
    return Clip(path, dur, w, h, float(Fraction(fps)), has_audio(spec), length=dur, shot=shot_time(path))


def shot_time(path):
    """推測這支影片開始拍攝的時間（時鐘秒數）；推不出來回傳 None。"""
    m = re.search(r"(\d{4})-(\d\d)-(\d\d)[ _T](\d\d)-(\d\d)-(\d\d)", os.path.basename(path))
    if m:  # OBS 的預設檔名就是開始錄影的本地時間
        try:
            return datetime(*map(int, m.groups())).timestamp()
        except ValueError:
            pass
    # 手機：檔案內記錄的拍攝時間（UTC）。
    # shortcut: iPhone 記的是開始時間；有些 Android 記的是結束時間，遇到再改成減掉影片長度
    out = quiet([FFPROBE, "-v", "error", "-show_entries", "format_tags=creation_time", "-of", "json", path]).stdout
    try:
        return datetime.fromisoformat(json.loads(out)["format"]["tags"]["creation_time"].replace("Z", "+00:00")).timestamp()
    except (ValueError, KeyError):
        return None


def compose_args(clips, size, fps, t0=0.0, t1=None, audio=True):
    """把時間軸的 [t0, t1) 合成為 size 大小的畫面，回傳 ffmpeg 的輸入與濾鏡參數（不含編碼器與輸出檔）。
    clips 前面的影片疊在上層。"""
    W, H = size
    t1 = max(c.end for c in clips) if t1 is None else t1
    args, parts, mix = [], [f"color=c=black:s={W}x{H}:r={fps:g}:d={t1 - t0:.3f}[bg0]"], []
    n = 0
    for c in reversed(clips):  # 先疊下層
        a, b = max(c.start, t0), min(c.end, t1)  # 這支影片在這段時間裡實際出現的範圍
        if b - a < 0.001:
            continue
        args += ["-ss", f"{c.trim + a - c.start:.3f}", "-t", f"{b - a:.3f}", "-i", c.path]
        w = max(2, round(c.w * W / 2) * 2)
        h = max(2, round(w / c.aspect / 2) * 2)
        # setpts 把這支影片延後到它在時間軸上的位置；eof_action=pass 讓它播完後底下的畫面繼續
        parts.append(f"[{n}:v:0]scale={w}:{h},setsar=1,setpts=PTS-STARTPTS+{a - t0:.3f}/TB[v{n}]")
        parts.append(f"[bg{n}][v{n}]overlay={round(c.x * W)}:{round(c.y * H)}:eof_action=pass[bg{n + 1}]")
        if audio and c.audio and not c.mute:
            parts.append(f"[{n}:a:0]adelay={round((a - t0) * 1000)}:all=1[a{n}]")
            mix.append(f"[a{n}]")
        n += 1
    maps = ["-map", f"[bg{n}]"]
    if len(mix) > 1:
        parts.append("".join(mix) + f"amix=inputs={len(mix)}:normalize=0[a]")
        mix = ["[a]"]
    if mix:
        maps += ["-map", mix[0]]
    return args + ["-filter_complex", ";".join(parts), *maps, "-t", f"{t1 - t0:.3f}"]


def render_frame(clips, size, t):
    """合成時間軸第 t 秒的單格畫面，回傳 rgb24 位元組（失敗時長度會不對）。"""
    return quiet([FFMPEG, "-v", "error", *compose_args(clips, size, 30, t, t + 0.2, audio=False),
                  "-frames:v", "1", "-f", "rawvideo", "-pix_fmt", "rgb24", "-"]).stdout


def export(clips, size, fps, venc, out, on_progress=lambda frac, mode: None, t0=0.0):
    """依時間軸與版面合成並輸出成 out；out=None 時改成從 t0 開始的成品預覽。"""
    check_out(out, [c.path for c in clips])
    report = lambda frac: on_progress(frac, "compose")
    report(0)
    run_ffmpeg(compose_args(clips, size, fps, t0) + ["-pix_fmt", "yuv420p", *venc, *AUDIO],
               out, max(c.end for c in clips) - t0, report)
    return "compose"


class App:
    PAD, RULER, ROW = 10, 22, 44  # 時間軸：左邊留白、刻度列高度、每一軌高度
    FPS = 15                      # 畫布內播放的每秒格數
    MAX_VIEW = 960                # 畫布上的預覽最多畫這麼寬，再大播放會跟不上

    def __init__(self, root, paths=()):
        self.root = root
        self.clips, self.sel = [], None
        self.playhead, self.pps = 0.0, 20.0  # 播放頭位置（秒）、時間軸每秒幾個像素
        self.drag = None                     # 進行中的拖曳：(種類, 影片, 起始值…)
        self.thumbs = {}                     # 影片路徑 → 縮圖（要留著參照，否則圖會被回收）
        self.img = None                      # 畫布目前顯示的合成畫面
        self.frames = queue.Queue(maxsize=3)  # 背景送來的畫面：(token, 尺寸, 資料)
        self.token = 0                       # 每次重新要畫面就加一，用來丟掉過期的畫面
        self.player = None                   # 畫布內播放用的 ffmpeg
        self.pending = None                  # 排程中的重新合成
        self.shown = 0                       # 已顯示幾格畫面（介面檢查用）
        self.gpu, self.gpu_hint = detect_gpu()
        self.build()
        self.add(paths)
        self.next_tick = time.time()
        self.tick()

    # ---------- 介面 ----------

    def build(self):
        root = self.root
        root.title("影片串接／合成")
        root.geometry("1200x820")
        root.protocol("WM_DELETE_WINDOW", self.on_close)

        side = ttk.Frame(root, padding=8)  # 最先放，右側面板才會佔滿整個視窗高度而不被時間軸擠掉
        side.pack(side="right", fill="y")
        bottom = ttk.Frame(root, padding=(8, 4, 8, 8))
        bottom.pack(side="bottom", fill="x")
        self.bar = ttk.Progressbar(bottom, maximum=1.0)
        self.bar.pack(fill="x")
        self.status = ttk.Label(bottom, text=self.gpu_hint or "畫布：拖影片框移動、拖右下角縮放。時間軸：拖色塊對齊時間、"
                                                              "拖色塊邊緣修剪，左右鍵微調一格。")
        self.status.pack(anchor="w", pady=(4, 0))

        tlf = ttk.Frame(root, padding=(8, 0))
        tlf.pack(side="bottom", fill="x")
        self.tl = tk.Canvas(tlf, height=self.RULER + self.ROW * 4, bg="#202124", highlightthickness=0, takefocus=1)
        ctl = ttk.Frame(tlf)
        ctl.pack(fill="x", pady=(0, 4))
        self.play_btn = ttk.Button(ctl, text="▶ 播放", width=9, command=self.toggle_play)
        self.play_btn.pack(side="left")
        self.popout_btn = ttk.Button(ctl, text="彈出播放（有聲音）", command=lambda: self.run_export(True))
        self.popout_btn.pack(side="left", padx=6)
        self.time_lbl = ttk.Label(ctl)
        self.time_lbl.pack(side="left", padx=6)
        ttk.Button(ctl, text="顯示全部", command=self.fit_timeline).pack(side="right")
        self.zoom = ttk.Scale(ctl, from_=-3, to=8, length=160, command=self.on_zoom)
        self.zoom.pack(side="right", padx=6)
        ttk.Label(ctl, text="時間軸縮放").pack(side="right")
        xs = ttk.Scrollbar(tlf, orient="horizontal", command=self.tl.xview)
        ys = ttk.Scrollbar(tlf, orient="vertical", command=self.tl.yview)
        self.tl.config(xscrollcommand=xs.set, yscrollcommand=ys.set)
        xs.pack(side="bottom", fill="x")
        ys.pack(side="right", fill="y")
        self.tl.pack(fill="x")
        self.tl.bind("<ButtonPress-1>", self.tl_press)
        self.tl.bind("<B1-Motion>", self.tl_drag)
        self.tl.bind("<ButtonRelease-1>", self.end_drag)
        self.tl.bind("<Left>", lambda e: self.nudge(-1))
        self.tl.bind("<Right>", lambda e: self.nudge(1))

        def group(title):
            frame = ttk.LabelFrame(side, text=title, padding=6)
            frame.pack(fill="x", pady=(0, 6))
            return frame

        def buttons(parent, *items):  # 一排等寬按鈕，回傳建立的按鈕
            row = ttk.Frame(parent)
            row.pack(fill="x", pady=1)
            made = [ttk.Button(row, text=text, command=cmd) for text, cmd in items]
            for b in made:
                b.pack(side="left", fill="x", expand=True, padx=1)
            return made

        def field(parent, text, widget):  # 一列「標籤 + 輸入元件」
            row = ttk.Frame(parent)
            row.pack(fill="x", pady=1)
            ttk.Label(row, text=text).pack(side="left")
            w = widget(row)
            w.pack(side="right")
            return w

        def combo(parent, text, values, default, editable=True):
            box = field(parent, text, lambda row: ttk.Combobox(
                row, values=values, width=14, state="normal" if editable else "readonly"))
            box.set(default)
            for event in ("<<ComboboxSelected>>", "<Return>", "<FocusOut>"):
                box.bind(event, lambda e: self.refresh())
            return box

        g = group("影片（上面的軌道會蓋住下面的）")
        buttons(g, ("加入影片…", self.browse), ("移除", self.remove))
        buttons(g, ("上移一層", lambda: self.reorder(-1)), ("下移一層", lambda: self.reorder(1)))
        g = group("版面")
        buttons(g, ("全畫面", lambda: self.layout("fit")), ("左右並排", lambda: self.layout("side")),
                ("子母畫面", lambda: self.layout("pip")))
        g = group("時間")
        buttons(g, ("依序排列", lambda: self.arrange(True)), ("同時開始", lambda: self.arrange(False)))
        buttons(g, ("依拍攝時間對齊", self.align))

        g = group("選取的影片")
        self.name_lbl = ttk.Label(g, width=34)
        self.name_lbl.pack(anchor="w")
        self.props = {}
        for key, text in (("start", "開始時間（秒）"), ("trim", "開頭剪掉（秒）"), ("length", "使用長度（秒）")):
            entry = self.props[key] = field(g, text, lambda row: ttk.Entry(row, width=10))
            entry.bind("<Return>", self.apply_props)
            entry.bind("<FocusOut>", self.apply_props)
        self.mute = tk.BooleanVar()
        ttk.Checkbutton(g, text="靜音", variable=self.mute, command=self.apply_props).pack(anchor="w")

        g = group("輸出")
        self.res = combo(g, "解析度", ["1920x1080", "2560x1440", "3840x2160", "1280x720", "1080x1920"], "1920x1080")
        self.fps = combo(g, "幀率", ["24", "25", "30", "50", "60"], "30")
        self.quality = combo(g, "畫質", list(QUALITY), "高", editable=False)
        # 內顯（qsv）預設用 CPU：實測這類合成的瓶頸在縮放與疊圖（都在 CPU 上做），內顯編碼反而比較慢。
        # shortcut: 獨顯預設用 GPU 是假設它比較快，這台電腦驅動太舊還沒實測過；更新驅動後量一次再定案
        encs = ["CPU"] + ([f"GPU（{self.gpu}）"] if self.gpu else [])
        if self.gpu and self.gpu != "h264_qsv":
            encs.reverse()
        self.enc = combo(g, "編碼", encs, encs[0], editable=False)
        self.export_btn, = buttons(g, ("匯出…", self.run_export))
        g = group("無損串接（規格相同才行，不重新編碼）")
        self.join_btn, self.join_pv = buttons(g, ("串接…", self.run_join), ("預覽", lambda: self.run_join(True)))
        self.job_btns = (self.export_btn, self.popout_btn, self.join_btn, self.join_pv)

        self.cv = tk.Canvas(root, bg="#3c4043", highlightthickness=0)
        self.cv.pack(side="left", fill="both", expand=True, padx=(8, 0), pady=8)
        self.cv.bind("<ButtonPress-1>", self.cv_press)
        self.cv.bind("<B1-Motion>", self.cv_drag)
        self.cv.bind("<ButtonRelease-1>", self.end_drag)
        self.cv.bind("<Configure>", lambda e: self.refresh())

    # ---------- 模型的小工具 ----------

    def size(self):
        return parse_size(self.res.get()) or (1920, 1080)

    def rate(self):
        try:
            return min(max(float(self.fps.get()), 1.0), 120.0)
        except ValueError:
            return 30.0

    def total(self):
        return max((c.end for c in self.clips), default=0.0)

    def hn(self, c):
        """影片框的高度，相對於輸出畫面高度的比例。"""
        W, H = self.size()
        return c.w * W / c.aspect / H

    def view(self):
        """輸出畫面在畫布上的 (左, 上, 寬, 高)，單位是螢幕像素。"""
        W, H = self.size()
        cw, ch = self.cv.winfo_width(), self.cv.winfo_height()
        s = min(max(cw - 24, 50) / W, max(ch - 24, 50) / H, self.MAX_VIEW / W)
        pw, ph = max(int(W * s) // 2 * 2, 2), max(int(H * s) // 2 * 2, 2)
        return (cw - pw) // 2, (ch - ph) // 2, pw, ph

    def box(self, c):
        """影片框在畫布上的 (左, 上, 寬, 高)。"""
        ox, oy, pw, ph = self.view()
        return ox + c.x * pw, oy + c.y * ph, c.w * pw, self.hn(c) * ph

    def active(self):
        """播放頭所在時間有出現的影片，上層在前。"""
        return [c for c in self.clips if c.start <= self.playhead < c.end]

    def snapshot(self):
        return [replace(c) for c in self.clips]  # 給背景執行緒用的複本

    # ---------- 影片、版面、時間 ----------

    def browse(self):
        types = [("影片", "*.mp4 *.mkv *.mov *.avi *.ts *.webm *.m4v *.flv *.wmv"), ("所有檔案", "*.*")]
        self.add(sorted(filedialog.askopenfilenames(filetypes=types)))  # 對話框回傳順序不固定，先依檔名排

    def add(self, paths):
        for path in paths:
            try:
                c = load_clip(path)
            except RuntimeError as e:
                messagebox.showerror("無法加入", str(e))
                continue
            if not self.clips:  # 第一支影片決定預設的輸出解析度與幀率
                self.res.set(f"{c.src_w}x{c.src_h}")
                self.fps.set(f"{c.fps:g}")
            c.start = self.total()  # 預設接在最後面，也就是依序串接
            self.clips.append(c)
            self.fit(c)
        if paths:
            self.sel = self.sel or (self.clips[0] if self.clips else None)
            self.fit_timeline()
            self.load_thumbs()
            self.refresh()

    def load_thumbs(self):  # 一次只做一張再排下一輪，加入很多影片時視窗才不會卡住
        for c in self.clips:
            if c.path not in self.thumbs:
                png = frame_png(c.path, 0, *THUMB)
                self.thumbs[c.path] = tk.PhotoImage(data=base64.b64encode(png)) if png else ""
                self.draw_tl()
                self.root.after(1, self.load_thumbs)
                return

    def remove(self):
        if self.sel:
            self.clips.remove(self.sel)
            self.sel = None
            self.playhead = min(self.playhead, self.total())
            self.refresh()

    def reorder(self, d):
        if self.sel:
            i = self.clips.index(self.sel)
            if 0 <= i + d < len(self.clips):
                self.clips[i], self.clips[i + d] = self.clips[i + d], self.clips[i]
                self.refresh()

    def fit(self, c):
        """等比例放到最大並置中。"""
        W, H = self.size()
        c.w = min(1.0, c.aspect * H / W)
        c.x, c.y = (1 - c.w) / 2, (1 - self.hn(c)) / 2

    def layout(self, kind):
        W, H = self.size()
        if kind == "side" and self.clips:  # 等高並排，並把輸出寬度改成剛好貼合，才不會有黑邊
            widths = [round(H * c.aspect / 2) * 2 for c in self.clips]
            W = sum(widths)
            self.res.set(f"{W}x{H}")
            x = 0
            for c, w in zip(self.clips, widths):
                c.x, c.y, c.w = x / W, 0.0, w / W
                x += w
        else:
            for c in self.clips:
                self.fit(c)
            if kind == "pip":  # 最下層鋪滿，其餘縮小疊在右上角往下排
                y = 0.03
                for c in self.clips[:-1]:
                    c.x, c.y, c.w = 0.68, y, 0.3
                    y += self.hn(c) + 0.02
        self.refresh()

    def arrange(self, sequential):
        t = 0.0
        for c in self.clips:
            c.start = t
            if sequential:
                t += c.length
        self.playhead = min(self.playhead, self.total())
        self.fit_timeline()
        self.refresh()

    def align(self):
        """依拍攝時間把每支影片放到時間軸上對應的位置（最早開拍的從 0 開始）。"""
        times = [c.shot + c.trim for c in self.clips if c.shot is not None]  # 每支影片第一格對應的時鐘時間
        when = lambda c: datetime.fromtimestamp(c.shot).strftime("%Y-%m-%d %H:%M:%S") if c.shot else "讀不到"
        listing = "\n".join(f"{os.path.basename(c.path)}：{when(c)}" for c in self.clips)
        if len(self.clips) < 2 or len(times) < len(self.clips) or max(times) - min(times) > 6 * 3600:
            messagebox.showinfo("無法依拍攝時間對齊",
                                "需要至少兩支影片，每支都讀得到拍攝時間，而且相差不超過 6 小時。\n\n" + listing
                                + "\n\n手機影片要用原始檔；經通訊軟體傳過的檔案，時間會變成傳送的時間。")
            return
        for c, t in zip(self.clips, times):
            c.start = t - min(times)
        self.playhead = min(self.playhead, self.total())
        self.fit_timeline()
        self.refresh()
        self.status.config(text="已依拍攝時間對齊（誤差約 1 秒）。要微調：點時間軸上的色塊後按左右鍵。")

    def nudge(self, d):
        if self.sel:  # 左右鍵：選取的影片前後移動一格
            self.sel.start = max(0.0, self.sel.start + d / self.rate())
            self.refresh()

    # ---------- 選取的影片 ----------

    def select(self, c):
        self.sel = c
        self.show_props()
        self.draw_tl()
        self.draw_canvas()

    def show_props(self):
        c = self.sel
        self.name_lbl.config(text=os.path.basename(c.path) if c else "（未選取）")
        for key, entry in self.props.items():
            entry.delete(0, "end")
            if c:
                entry.insert(0, f"{getattr(c, key):.3f}")
        self.mute.set(bool(c and c.mute))

    def apply_props(self, _event=None):
        c = self.sel
        if not c:
            return
        try:
            start, trim, length = (parse_time(self.props[k].get()) for k in ("start", "trim", "length"))
        except ValueError:
            self.show_props()  # 格式不對就還原
            return
        c.trim = min(trim, c.dur - 0.1)
        c.length = min(max(length, 0.1), c.dur - c.trim)
        c.start, c.mute = start, self.mute.get()
        self.refresh()

    # ---------- 畫面更新 ----------

    def refresh(self):
        """模型改變後：停止播放、重畫時間軸與影片框，並在背景重新合成畫布上的畫面。"""
        self.stop_play()
        self.show_props()
        self.draw_tl()
        self.draw_canvas()
        self.schedule_still()

    def schedule_still(self):  # 連續操作時不要每動一下就重新合成一次
        if self.pending:
            self.root.after_cancel(self.pending)
        self.pending = self.root.after(120, self.request_still)

    def request_still(self):
        self.pending = None
        if self.player:
            return
        self.token += 1
        token, size, t, clips = self.token, self.view()[2:], self.playhead, self.snapshot()
        threading.Thread(daemon=True, target=lambda: self.frames.put(
            (token, size, render_frame(clips, size, t) if clips else b""))).start()

    def tick(self):
        """固定頻率把背景送來的畫面顯示出來；播放中每顯示一格就把播放頭往前推。"""
        while True:
            try:
                token, size, raw = self.frames.get_nowait()
            except queue.Empty:
                break
            if token != self.token:
                continue  # 過期的畫面
            if raw is None:
                self.stop_play()  # 播完了
            else:
                ok = len(raw) == size[0] * size[1] * 3
                self.img = tk.PhotoImage(data=b"P6 %d %d 255\n" % size + raw) if ok else None
                self.shown += 1
                if self.player:
                    self.set_playhead(self.playhead + 1 / self.FPS, render=False)
                self.draw_canvas()
            break
        self.next_tick = max(self.next_tick + 1 / self.FPS, time.time())  # 對著時鐘排程，播放速度才準
        self.root.after(max(1, int((self.next_tick - time.time()) * 1000)), self.tick)

    def set_playhead(self, t, render=True):
        self.playhead = min(max(t, 0.0), self.total())
        self.time_lbl.config(text=f"{fmt(self.playhead)} / {fmt(self.total())}")
        x = self.PAD + self.playhead * self.pps
        self.tl.coords("head", x, 0, x, 10000)  # 只移動播放頭那條線，不重畫整條時間軸
        if render:
            self.draw_canvas()
            self.schedule_still()

    def draw_canvas(self):
        cv = self.cv
        cv.delete("all")
        ox, oy, pw, ph = self.view()
        cv.create_rectangle(ox, oy, ox + pw, oy + ph, fill="black", outline="")
        if self.img:
            cv.create_image(ox, oy, anchor="nw", image=self.img)
        if not self.clips:
            cv.create_text(ox + pw / 2, oy + ph / 2, fill="#bdc1c6", text="按右邊的「加入影片…」開始")
        if self.player:
            return  # 播放中不畫影片框，免得擋畫面
        for c in reversed(self.active()):  # 上層的框最後畫
            x, y, w, h = self.box(c)
            sel = c is self.sel
            cv.create_rectangle(x, y, x + w, y + h, outline="#fbbc04" if sel else "#ffffff",
                                width=2 if sel else 1, dash=() if sel else (4, 4))
            if sel:  # 右下角的縮放把手
                cv.create_rectangle(x + w - 7, y + h - 7, x + w + 7, y + h + 7, fill="#fbbc04", outline="black")

    def draw_tl(self):
        tl, pps = self.tl, self.pps
        tl.delete("all")
        total = self.total()
        tl.config(scrollregion=(0, 0, self.PAD * 2 + total * pps + 200,
                                self.RULER + self.ROW * max(len(self.clips), 1)))
        step = next((s for s in (0.1, 0.5, 1, 2, 5, 10, 30, 60, 300, 600, 1800) if s * pps >= 70), 3600)
        for i in range(int(total / step) + 2):
            x = self.PAD + i * step * pps
            tl.create_line(x, 0, x, self.RULER, fill="#9aa0a6")
            tl.create_text(x + 3, 2, anchor="nw", text=fmt(i * step), fill="#9aa0a6", font=("Segoe UI", 8))
        for i, c in enumerate(self.clips):
            y = self.RULER + i * self.ROW
            x0, x1 = self.PAD + c.start * pps, self.PAD + c.end * pps
            sel = c is self.sel
            tl.create_rectangle(x0, y + 2, x1, y + self.ROW - 2, fill="#1a73e8" if sel else "#5f6368",
                                outline="#e8eaed" if sel else "#80868b")
            tx = x0 + 5
            thumb = self.thumbs.get(c.path)
            if thumb and x1 - x0 > THUMB[0] + 8:
                tl.create_image(x0 + 3, y + 4, anchor="nw", image=thumb)
                tx += THUMB[0] + 3
            tl.create_text(tx, y + self.ROW / 2, anchor="w", fill="white",
                           text=os.path.basename(c.path) + ("（靜音）" if c.mute else ""))
        tl.create_line(0, 0, 0, 10000, fill="#ea4335", width=2, tags="head")
        self.set_playhead(self.playhead, render=False)

    def on_zoom(self, value):
        # 時間軸最寬畫到約三萬像素，再寬 Windows 的畫布會出問題
        self.pps = min(2 ** float(value), 30000 / max(self.total(), 1))
        self.draw_tl()

    def fit_timeline(self):
        self.root.update_idletasks()
        width = max(self.tl.winfo_width() - self.PAD * 2 - 30, 100)
        self.zoom.set(math.log2(max(width / max(self.total(), 1), 0.125)))
        self.on_zoom(self.zoom.get())

    # ---------- 滑鼠操作 ----------

    def cv_press(self, e):
        self.stop_play()
        act = self.active()
        if self.sel in act:
            x, y, w, h = self.box(self.sel)
            if abs(e.x - x - w) <= 9 and abs(e.y - y - h) <= 9:  # 按在縮放把手上
                self.drag = ("size", self.sel, e.x, self.sel.w)
                return
            act = [self.sel] + act  # 已選取的優先，這樣被蓋住的下層也拖得動
        for c in act:
            x, y, w, h = self.box(c)
            if x <= e.x <= x + w and y <= e.y <= y + h:
                self.drag = ("move", c, e.x, e.y, c.x, c.y)
                self.select(c)
                return
        self.select(None)

    def cv_drag(self, e):
        if not self.drag or self.drag[0] not in ("move", "size"):
            return
        kind, c, *o = self.drag
        _, _, pw, ph = self.view()
        W, H = self.size()
        snap = lambda v, targets, tol: next((t for t in targets if abs(v - t) < tol), v)  # 靠近就吸附
        if kind == "move":
            c.x = snap(o[2] + (e.x - o[0]) / pw, (0, (1 - c.w) / 2, 1 - c.w), 8 / pw)
            c.y = snap(o[3] + (e.y - o[1]) / ph, (0, (1 - self.hn(c)) / 2, 1 - self.hn(c)), 8 / ph)
        else:  # 縮放時吸附到「右邊貼齊畫面」或「底邊貼齊畫面」
            c.w = snap(max(0.05, o[1] + (e.x - o[0]) / pw), (1 - c.x, (1 - c.y) * c.aspect * H / W), 8 / pw)
        self.draw_canvas()

    def tl_press(self, e):
        self.stop_play()
        self.tl.focus_set()
        x, y = self.tl.canvasx(e.x), self.tl.canvasy(e.y)
        i = int((y - self.RULER) // self.ROW)
        c = self.clips[i] if y >= self.RULER and 0 <= i < len(self.clips) else None
        x0, x1 = (self.PAD + c.start * self.pps, self.PAD + c.end * self.pps) if c else (0, -9)
        if x0 - 4 <= x <= x1 + 4:
            kind = "in" if x < x0 + 6 else "out" if x > x1 - 6 else "shift"  # 左邊緣、右邊緣、中間
            self.drag = (kind, c, x, c.start, c.trim, c.length)
            self.select(c)
        else:  # 按在空白處或刻度列：移動播放頭
            self.drag = ("head",)
            self.set_playhead((x - self.PAD) / self.pps)

    def tl_drag(self, e):
        if not self.drag or self.drag[0] in ("move", "size"):
            return
        x = self.tl.canvasx(e.x)
        if self.drag[0] == "head":
            self.set_playhead((x - self.PAD) / self.pps)
            return
        kind, c, x_from, start, trim, length = self.drag
        d = (x - x_from) / self.pps
        if kind == "shift":
            c.start = max(0.0, start + d)
        elif kind == "in":  # 剪開頭：右端不動；不能剪成負的，也不能把開始時間推到 0 以前
            d = min(max(d, -trim, -start), length - 0.1)
            c.start, c.trim, c.length = start + d, trim + d, length - d
        else:  # 剪結尾：不能超過原始影片長度
            c.length = min(max(length + d, 0.1), c.dur - trim)
        self.show_props()
        self.draw_tl()

    def end_drag(self, _event):
        if self.drag:
            self.drag = None
            self.refresh()

    # ---------- 畫布內播放 ----------

    def toggle_play(self):
        if self.player:
            self.stop_play()
            return
        if not self.clips:
            return
        if self.playhead >= self.total() - 0.1:
            self.playhead = 0.0
        self.token += 1
        token, size = self.token, self.view()[2:]
        args = compose_args(self.snapshot(), size, self.FPS, self.playhead, audio=False)
        self.player = proc = subprocess.Popen(
            [FFMPEG, "-v", "error", *args, "-f", "rawvideo", "-pix_fmt", "rgb24", "-"], stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL, stdin=subprocess.DEVNULL, creationflags=NO_WINDOW)

        def reader():
            n = size[0] * size[1] * 3
            while len(raw := proc.stdout.read(n)) == n:
                self.frames.put((token, size, raw))  # 佇列滿了會在這裡等，ffmpeg 就不會衝得比播放快
            self.frames.put((token, size, None))     # 播完了

        threading.Thread(target=reader, daemon=True).start()
        self.play_btn.config(text="■ 停止")
        self.draw_canvas()

    def stop_play(self):
        if self.player:
            self.player.kill()
            self.player = None
            self.token += 1  # 還在路上的畫面全部作廢
            self.play_btn.config(text="▶ 播放")
            self.draw_canvas()
            self.schedule_still()

    # ---------- 匯出 ----------

    def run_job(self, default_name, job, preview):
        """問輸出檔名，然後在背景執行 job(out, on_progress) 並更新進度。
        preview=True 時不問檔名也不寫檔（out=None），直接播放成品。"""
        self.stop_play()
        out = None
        if not preview:
            ext = os.path.splitext(default_name)[1]
            out = filedialog.asksaveasfilename(
                initialdir=os.path.dirname(self.clips[0].path), initialfile=default_name, defaultextension=ext,
                filetypes=[("影片", "*" + ext), ("MP4", "*.mp4"), ("MKV", "*.mkv")])
            if not out:
                return
        state = {"frac": 0, "mode": None, "done": None}  # done: None=進行中，Exception=失敗，其他=完成的模式

        def work():
            try:
                state["done"] = job(out, lambda frac, mode: state.update(frac=frac, mode=mode))
            except Exception as e:
                state["done"] = e

        def poll():  # tkinter 只能在主執行緒更新畫面，所以用輪詢
            self.bar["value"] = state["frac"]
            done = state["done"]
            if done is None:
                self.status.config(text="分析影片中…" if state["mode"] is None
                                   else f"{MODE[state['mode']]}：播放中，關閉播放器視窗即結束" if preview
                                   else f"{MODE[state['mode']]}中… {state['frac']:.0%}")
                self.root.after(200, poll)
                return
            for b in self.job_btns:
                b.config(state="normal")
            if isinstance(done, Exception):
                self.status.config(text="失敗")
                messagebox.showerror("失敗", str(done))
            elif preview:
                self.status.config(text="播放結束")
            else:
                self.bar["value"] = 1
                self.status.config(text=f"{MODE[done]}完成：{out}")
                messagebox.showinfo("完成", f"{MODE[done]}完成：\n{out}")

        for b in self.job_btns:
            b.config(state="disabled")
        threading.Thread(target=work, daemon=True).start()
        poll()

    def run_export(self, preview=False):
        size = parse_size(self.res.get())
        if not self.clips or not size:
            messagebox.showinfo("影片串接／合成", "請先加入影片" if size else "解析度請輸入像 1920x1080 的格式")
            return
        clips, fps = self.snapshot(), self.rate()
        gpu = self.gpu if self.enc.get() != "CPU" and max(size) <= 4096 else None  # GPU 編碼器最大只到 4096
        venc = ENCODERS[gpu or "libx264"](QUALITY[self.quality.get()])
        t0 = self.playhead if preview and self.playhead < self.total() - 0.1 else 0.0
        self.run_job("output.mp4", lambda out, prog: export(clips, size, fps, venc, out, prog, t0), preview)

    def run_join(self, preview=False):
        files = [c.path for c in self.clips]
        if len(files) < 2:
            messagebox.showinfo("影片串接／合成", "請至少加入兩支影片")
            return
        self.run_job("merged" + os.path.splitext(files[0])[1].lower(),
                     lambda out, prog: concat(files, out, prog), preview)

    def on_close(self):
        if _proc and _proc.poll() is None:
            if not messagebox.askokcancel("影片串接／合成", "尚未完成，確定要中止並關閉嗎？"):
                return
            _proc.kill()
        if self.player:
            self.player.kill()
        self.root.destroy()


def main(paths):
    root = tk.Tk()
    if not (FFMPEG and FFPROBE and FFPLAY):
        root.withdraw()
        messagebox.showerror("找不到 ffmpeg", "請先安裝 ffmpeg：\nwinget install Gyan.FFmpeg.Essentials")
        return
    App(root, [os.path.abspath(p) for p in paths if os.path.isfile(p)])  # 拖到圖示上的檔案
    root.mainloop()


def make_clip(folder, name, size, secs=1, audio=True):
    """產生測試用的影片。"""
    path = os.path.join(folder, name)
    sound = ["-f", "lavfi", "-i", f"sine=d={secs}"] if audio else []
    subprocess.run([FFMPEG, "-v", "error", "-f", "lavfi", "-i", f"testsrc=d={secs}:s={size}:r=30",
                    *sound, "-pix_fmt", "yuv420p", path], check=True)
    return path


def rejects(error, func, *args):
    """func(*args) 有沒有如預期丟出 error。"""
    try:
        func(*args)
    except error:
        return True
    return False


def selftest():
    assert (parse_time("1:30"), parse_time(""), parse_time(" 2.5 ")) == (90, 0, 2.5)
    assert all(rejects(ValueError, parse_time, bad) for bad in ("-1", "abc", "nan"))
    assert parse_size("1920x1080") == (1920, 1080) and parse_size(" 1281 × 721 ") == (1280, 720)
    assert parse_size("abc") is None and parse_size("10x1080") is None and parse_size("99999x1080") is None

    with tempfile.TemporaryDirectory() as d:
        a, b = make_clip(d, "a.mkv", "320x240"), make_clip(d, "b 中文'.mkv", "320x240")
        c, silent = make_clip(d, "c.mp4", "640x360"), make_clip(d, "silent.mp4", "320x240", audio=False)
        out = lambda name: os.path.join(d, name)

        assert frame_png(a, 0.5, *THUMB).startswith(b"\x89PNG")
        assert frame_png(a, 99, *THUMB) == b"", "超過影片長度時應該沒有畫面"

        # 無損串接
        assert concat([a, b], out("same.mkv")) is True
        assert abs(probe(out("same.mkv"))[1] - 2) < 0.2
        assert rejects(RuntimeError, concat, [a, c], out("x.mkv")), "規格不同不能無損串接"
        assert rejects(RuntimeError, concat, [a, b], a), "輸出檔等於來源檔時應該拒絕"

        # 手機直拍（帶旋轉標記）：顯示的寬高要對調
        rot = out("rot.mp4")
        subprocess.run([FFMPEG, "-v", "error", "-display_rotation", "90", "-i", c, "-c", "copy", rot], check=True)
        assert (load_clip(rot).src_w, load_clip(rot).src_h) == (360, 640)
        assert rejects(RuntimeError, load_clip, out("nope.mp4"))

        # 拍攝時間：OBS 檔名（本地時間）與手機檔案內的標記（UTC）
        assert shot_time(a) is None
        assert shot_time("x/2026-07-22 11-19-59.mkv") == datetime(2026, 7, 22, 11, 19, 59).timestamp()
        subprocess.run([FFMPEG, "-v", "error", "-i", c, "-c", "copy", "-metadata",
                        "creation_time=2026-07-22T03:20:09Z", out("phone.mp4")], check=True)
        assert shot_time(out("phone.mp4")) == datetime.fromisoformat("2026-07-22T03:20:09+00:00").timestamp()

        # 合成：依序（a 播完接 c），輸出用 a 的大小
        cpu = ENCODERS["libx264"](23)
        ca, cc = load_clip(a), load_clip(c)
        cc.start = 1.0
        assert export([ca, cc], (320, 240), 30, cpu, out("seq.mp4")) == "compose"
        spec, dur = probe(out("seq.mp4"))
        assert spec[0][2:4] == (320, 240) and abs(dur - 2) < 0.2 and has_audio(spec), (spec, dur)

        # 合成：左右並排 + 修剪（a 只用後半秒），0.5 秒後左半邊應該變黑
        ca.trim, ca.length, ca.w = 0.5, 0.5, 320 / 746
        cc.start, cc.x, cc.w = 0.0, 320 / 746, 426 / 746
        export([ca, cc], (746, 240), 30, cpu, out("side.mp4"))
        spec, dur = probe(out("side.mp4"))
        assert spec[0][2:4] == (746, 240) and abs(dur - 1) < 0.2, (spec, dur)
        for t, left_visible in ((0.2, True), (0.7, False)):
            raw = render_frame([ca, cc], (372, 120), t)
            assert len(raw) == 372 * 120 * 3
            row = raw[60 * 372 * 3:61 * 372 * 3]  # 畫面正中間那一橫列
            left, right = row[:150 * 3], row[180 * 3:]
            assert (sum(left) / len(left) > 40) == left_visible and sum(right) / len(right) > 40, t

        # 靜音：全部靜音就沒有聲音軌
        ca.mute = cc.mute = True
        export([ca, cc], (746, 240), 30, cpu, out("mute.mp4"))
        assert not has_audio(probe(out("mute.mp4"))[0])

        # GPU：這台電腦有的話實際編一次
        gpu, hint = detect_gpu()
        if gpu:
            export([ca, cc], (746, 240), 30, ENCODERS[gpu](23), out("gpu.mp4"))
            assert abs(probe(out("gpu.mp4"))[1] - 1) < 0.2
        print("GPU 編碼器：", gpu or "沒有，會用 CPU", "|", hint or "沒有提示")

        # 成品預覽（out=None）：會跳出無聲的播放器視窗各約 1～2 秒，播完自動關閉
        assert concat([silent, silent], None) is True
        assert export([load_clip(silent)], (320, 240), 30, cpu, None) == "compose"
        assert rejects(RuntimeError, preview_ffmpeg, ["-i", out("nope.mp4")]), "來源讀不到時預覽應該回報失敗"
    print("selftest OK")


def guitest():
    """用程式模擬滑鼠操作來檢查介面。會跳出視窗幾秒鐘。"""
    with tempfile.TemporaryDirectory() as d:
        root = tk.Tk()
        app = App(root, [make_clip(d, "wide.mp4", "640x360", 4, audio=False),
                         make_clip(d, "tall.mp4", "360x640", 4, audio=False)])

        def pump(secs):
            end = time.time() + secs
            while time.time() < end:
                root.update()
                time.sleep(0.01)

        def drag(widget, x0, y0, dx, dy):
            x0, y0 = round(x0), round(y0)
            widget.event_generate("<ButtonPress-1>", x=x0, y=y0)
            widget.event_generate("<B1-Motion>", x=x0 + dx, y=y0 + dy)
            widget.event_generate("<ButtonRelease-1>", x=x0 + dx, y=y0 + dy)
            pump(0.2)

        near = lambda got, want: abs(got - want) < 0.01
        pump(1.5)
        wide, tall = app.clips
        assert app.res.get() == "640x360" and (wide.start, tall.start) == (0, 4), "預設：第一支決定解析度、依序排列"
        assert app.img and (app.img.width(), app.img.height()) == app.view()[2:], "畫布應該已經顯示合成畫面"

        app.arrange(False)
        app.layout("side")
        pump(0.5)
        assert app.res.get() == "842x360" and near(tall.x, 640 / 842), "左右並排會把輸出寬度改成剛好貼合"
        pw = app.view()[2]

        x, y, w, h = app.box(tall)  # 畫布：拖影片框
        drag(app.cv, x + w / 2, y + h / 2, -50, 0)
        assert app.sel is tall and near(tall.x, 640 / 842 - 50 / pw) and tall.y == 0
        w0 = tall.w
        x, y, w, h = app.box(tall)  # 畫布：拖右下角把手縮小
        drag(app.cv, x + w, y + h, -30, -30)
        assert near(tall.w, w0 - 30 / pw)
        drag(app.cv, 3, 3, 0, 0)    # 點空白處取消選取
        assert app.sel is None

        pps, row = app.pps, app.RULER + app.ROW + app.ROW // 2  # 時間軸第二軌（tall）
        drag(app.tl, app.PAD + 2 * pps, row, 60, 0)             # 拖色塊中間：整段往後移
        assert app.sel is tall and near(tall.start, 60 / pps) and near(tall.length, 4)
        end = tall.end
        drag(app.tl, app.PAD + tall.start * pps + 2, row, 30, 0)  # 拖左邊緣：剪開頭，右端不動
        assert near(tall.trim, 30 / pps) and near(tall.end, end)
        drag(app.tl, app.PAD + tall.end * pps - 2, row, -30, 0)   # 拖右邊緣：剪結尾
        assert near(tall.end, end - 30 / pps)
        drag(app.tl, app.PAD + 1.0 * pps, 5, 0, 0)                # 點刻度列：移動播放頭
        assert near(app.playhead, 1.0)

        app.props["start"].delete(0, "end")  # 屬性欄位與靜音
        app.props["start"].insert(0, "0.5")
        app.mute.set(True)
        app.apply_props()
        assert tall.start == 0.5 and tall.mute

        wide.shot, tall.shot, tall.trim, tall.length = 1000.0, 1010.0, 0.5, 3.0  # 依拍攝時間對齊
        app.align()
        assert wide.start == 0 and tall.start == 10.5, "晚 10 秒開拍、又剪掉開頭 0.5 秒，應該從 10.5 秒開始"
        app.arrange(False)

        app.set_playhead(0)  # 畫布內播放
        pump(0.5)
        shown = app.shown
        app.toggle_play()
        pump(2.5)
        assert app.player and app.playhead > 1.2 and app.shown - shown > 15, (app.playhead, app.shown - shown)
        app.toggle_play()
        pump(0.5)
        assert app.player is None
        print(f"播放 2.5 秒：播放頭走到 {app.playhead:.2f} 秒，顯示 {app.shown - shown} 格，預覽大小 {app.view()[2:]}")
        root.destroy()
    print("guitest OK")


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        selftest()
    elif "--guitest" in sys.argv:
        guitest()
    else:
        main(sys.argv[1:])
