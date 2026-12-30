"""Check the designs over groups of prime order used in the lemma on quotients of odd prime order.

Standard library only. The tables are read from the paper's source, so the check
covers what is printed. Every pair of points must see every residue exactly once.
"""
from itertools import combinations
from pathlib import Path
import re

TEX = (Path(__file__).resolve().parent.parent / "paper" / "reductions.tex").read_text()


def covers_once(p, points, blocks):
    seen = {}
    for block in blocks:
        for (a, x), (b, y) in combinations(sorted(block.items(), key=lambda item: str(item[0])), 2):
            seen[a, b, (x - y) % p] = seen.get((a, b, (x - y) % p), 0) + 1
    want = {(a, b, d) for a, b in combinations(sorted(points, key=str), 2) for d in range(p)}
    return seen == dict.fromkeys(want, 1)


def five_points():
    rows = re.findall(r"(\d{4})\\ \\text\{on\}\\ (\d{4})", TEX)
    assert len(rows) == 5
    return [dict(zip(pts, map(int, labels))) for labels, pts in rows]


def eight_points():
    table = TEX.split(r"\text{Rows to translate}")[1].split(r"\end{array}")[0]
    base, p = {}, None
    for line in table.split(r"\\")[1:]:
        line = line.replace(r"\hline", "").strip()
        head = re.match(r"(\d*)&", line)
        entries = re.findall(r"\((\\infty|\d),(\d)\)", line)
        if head and entries:
            p = int(head.group(1)) if head.group(1) else p
            base.setdefault(p, []).append(entries)
    assert {q: len(b) for q, b in base.items()} == {3: 3, 5: 2, 7: 6}
    out = {}
    for q, rows in base.items():
        out[q] = [{("oo" if a == r"\infty" else (int(a) + s) % 7): int(x) for a, x in row}
                  for row in rows for s in range(7)]
    out[5].append({a: 0 for a in ["oo", *range(7)]})
    return out


if __name__ == "__main__":
    five = five_points()
    assert covers_once(3, "01234", five)
    assert not covers_once(3, "01234", five[1:])
    print("PASS p=3 v=5:", len(five), "blocks")
    for q, blocks in sorted(eight_points().items()):
        assert {len(b) for b in blocks} <= {3, 4, 5, 8}
        assert covers_once(q, ["oo", *range(7)], blocks)
        assert not covers_once(q, ["oo", *range(7)], blocks[1:])
        print(f"PASS p={q} v=8:", len(blocks), "blocks")
