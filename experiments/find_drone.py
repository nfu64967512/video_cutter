"""Throwaway experiment: can a plain image-processing rule find the drone, with no trained model?
Rule: a small dark blob that stands out from a smooth bright (sky-like) surrounding."""
import sys

import cv2
import numpy as np

src, outdir = sys.argv[1], sys.argv[2]
cap = cv2.VideoCapture(src)
fps = cap.get(cv2.CAP_PROP_FPS)
STEP = 3  # analyse every 3rd frame (~10 per second)


def find(frame, last):
    gray = cv2.cvtColor(frame, cv2.COLOR_BGR2GRAY)
    small = cv2.GaussianBlur(gray, (5, 5), 0)
    bg = cv2.blur(small, (61, 61))                        # local background brightness
    dark = cv2.subtract(bg, small)                        # how much darker than the surroundings
    mask = cv2.morphologyEx((dark > 28).astype(np.uint8), cv2.MORPH_CLOSE, np.ones((7, 7), np.uint8))
    n, _, stats, cents = cv2.connectedComponentsWithStats(mask)
    H, W = gray.shape
    best = None
    for i in range(1, n):
        x, y, w, h, area = stats[i]
        if not (25 <= area <= 6000) or x <= 2 or y <= 2 or x + w >= W - 2 or y + h >= H - 2:
            continue
        if not (0.35 <= w / h <= 3.0):
            continue
        # the ring around the blob must look like sky: bright and smooth
        pad = max(w, h)
        x0, y0, x1, y1 = max(x - pad, 0), max(y - pad, 0), min(x + w + pad, W), min(y + h + pad, H)
        ring = small[y0:y1, x0:x1].astype(np.float32)
        inner = np.zeros(ring.shape, bool)
        inner[y - y0:y - y0 + h, x - x0:x - x0 + w] = True
        outside = ring[~inner]
        if outside.mean() < 110 or outside.std() > 22:
            continue
        cx, cy = cents[i]
        score = float(dark[y:y + h, x:x + w].max()) + 0.02 * area
        if last is not None:                              # prefer staying near the previous position
            score -= 0.15 * np.hypot(cx - last[0], cy - last[1])
        if best is None or score > best[0]:
            best = (score, cx, cy, max(w, h))
    return best and best[1:]


hits, total, last, miss = {}, 0, None, 0
i = 0
while True:
    ok, frame = cap.read()
    if not ok:
        break
    if i % STEP == 0:
        total += 1
        r = find(frame, last)
        if r:
            hits[i] = r
            last, miss = r[:2], 0
        else:
            miss += 1
            if miss > 10:
                last = None
    i += 1

secs = sorted({int(k / fps) for k in hits})
print("analysed frames:", total, "| frames with a detection:", len(hits), "(%.0f%%)" % (100 * len(hits) / total))
print("seconds with at least one detection:", len(secs), "of", int(i / fps))
gaps = [s for s in range(int(i / fps)) if s not in secs]
print("seconds with none:", gaps)

# picture: one frame every 6 s with the detection drawn
tiles = []
for t in range(0, int(i / fps), 6):
    k = int(round(t * fps / STEP)) * STEP
    cap.set(cv2.CAP_PROP_POS_FRAMES, k)
    ok, frame = cap.read()
    if not ok:
        continue
    if k in hits:
        cx, cy, size = hits[k]
        cv2.circle(frame, (int(cx), int(cy)), int(size * 0.9 + 18), (0, 0, 255), 5)
    frame = cv2.resize(frame, (270, 480))
    cv2.putText(frame, f"{t}s", (8, 30), cv2.FONT_HERSHEY_SIMPLEX, 0.9, (0, 255, 255), 2)
    tiles.append(frame)
for n in range(0, len(tiles), 5):
    row = tiles[n:n + 5]
    while len(row) < 5:
        row.append(np.zeros_like(tiles[0]))
    cv2.imwrite(f"{outdir}/found_{n // 5}.png", cv2.hconcat(row))
print("sheets:", (len(tiles) + 4) // 5)
