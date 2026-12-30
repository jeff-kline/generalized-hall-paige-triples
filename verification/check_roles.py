"""Check the finite claims in the lemma on apex, base and spoke roles.

Standard library only. The bit strings and multiplier tables are read from the paper's source.
"""
from itertools import combinations, product
from pathlib import Path
import re

TEX = (Path(__file__).resolve().parent.parent / "paper" / "toolkit.tex").read_text()
BITS = {len(s): [int(c) for c in s] for s in re.findall(r"\\texttt\{([01]+)\}", TEX)}
W = {int(p): [int(x) for x in row.split("&")]
     for p, row in re.findall(r"p=(\d)&([\d&]+)", TEX)}
assert set(BITS) == {20, 56} and set(W) == {5, 7} and all(len(w) == 7 for w in W.values())


def supports(v):
    """(apex, cyclic list of the other points)."""
    if v == 5:
        return [(z, [(z + x) % 5 for x in (1, 2, 4, 3)]) for z in range(5)]
    rows = [(z, [x if x == 7 else (z + x) % 7 for x in (1, 3, 7, 6, 2, 4, 5)]) for z in range(7)]
    return rows + [(7, list(range(7)))]


for v in (5, 8):
    rows, s = [], iter(BITS[v * (v - 1)])
    for z, ring in supports(v):
        assert sorted([z, *ring]) == list(range(v))
        bit = {x: next(s) for x in ring}
        rows += [(z, x, y, bit[x], bit[y]) for x, y in zip(ring, ring[1:] + ring[:1])]
    base, spoke = {}, {}
    for z, x, y, sx, sy in rows:
        for b in (0, 1):
            bits = {z: b, x: b ^ sx, y: b ^ sy ^ 1}
            i, k = min(x, y), max(x, y)
            base.setdefault((i, k), []).append((bits[i], bits[k]))
            for leaf in (x, y):
                spoke.setdefault((z, leaf), []).append((b, bits[leaf]))
    four = sorted(product((0, 1), repeat=2))
    assert set(base) == set(combinations(range(v), 2)) and len(spoke) == v * (v - 1)
    assert all(sorted(c) == four for c in [*base.values(), *spoke.values()])
    print(f"PASS v={v}: {len(rows)} supports, each role twice, all four bit pairs once")
    if v == 8:
        for p, w in W.items():
            assert w[0] == 0 and all(w[a] % (p - 1) for a in range(1, 7))
            assert all((w[a] + w[-a % 7]) % (p - 1) == 0 for a in range(1, 7))
            for z, x, y, *_ in rows:
                if 7 not in (z, x, y):
                    assert (w[(x - z) % 7] + w[(y - x) % 7] + w[(z - y) % 7]) % (p - 1) == 0
            print(f"PASS multiplier table for p={p}")
