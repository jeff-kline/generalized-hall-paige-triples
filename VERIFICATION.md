# Verification

The evidence is the proof in the paper, the results it cites, and ten programs that check the finite steps listed in Section 9 of the paper. The [review record](audit/README.md) says who read what. No independent human expert has examined the proofs. No part is formalized in a proof assistant.

## Files

`make verify` runs the programs and then checks the digest of each file listed in `MANIFEST.sha256`, using `sha256sum` or `shasum -a 256`. The manifest covers every file of the release except itself.

## Computations

`make checks` runs the programs in [`verification/`](verification/). They need Python 3.9 or later and nothing outside its standard library. Set `PY` to choose the interpreter, for example `make checks PY=.venv/bin/python`. The recorded run took 87 seconds on a laptop with Python 3.9. Each program prints one line beginning with PASS for each claim, except `check_middle.py`, which prints the number of cells and labels it verified. A program stops with an error if a check fails.

| Program | Input | What it establishes |
|---|---|---|
| `check_quotients.py` | tables read from `paper/reductions.tex` | designs over the groups of order 3, 5 and 7 |
| `check_roles.py` | bit strings and tables read from `paper/toolkit.tex` | the schedule with three roles |
| `check_types.py` | none | a partition of the torus types for every field in the finite ranges: 29, 72 and 70 fields, and 53 and 50 fields with signs |
| `check_templates.py` | `templates.json`, `characteristic-three.txt` | the templates on five and eight points |
| `check_small.py` | `graph-rows.txt` | 21 rows, two directed schedules, one six-point trade |
| `check_alternating.py` | `small-alternating.txt` | the cell lists on 4 to 9 letters and the matchings for 14, 15 and 16 letters |
| `check_middle.py` | `middle-10.bin` to `middle-13.bin` | the cell lists on 10 to 13 letters: 2312, 25936, 33984 and 448960 cells |
| `check_roots.py` | tables read from `paper/exceptional.tex` | the reflecting roots for F4, E6, twisted E6, E7 and E8 |
| `check_f4.py` | colors read from `paper/exceptional.tex` | the Weyl words, the numerical bound at q = 4 and the colors at q = 2 |
| `check_rank_two.py` | none | words, roots and intersections for the hexagon and the octagon |

`check_middle.py --negative 10` replaces one entry of a list and must report a rejection.

The programs check that lists have the stated properties. They do not check the arguments that use the lists.

## Rebuilding the paper

`make paper` replaces `paper/main.pdf` with a rebuilt copy. It needs `pdflatex` and the packages `amsmath`, `amssymb`, `amsthm`, `booktabs`, `microtype`, `fancyhdr`, `geometry`, `xcolor` and `hyperref`, and it loads `glyphtounicode.tex` if present. It runs three passes and fails if the last log reports an undefined reference, an overfull box or a request to run LaTeX again. The recorded compiler is pdfTeX 3.141592653-2.6-1.40.22 (TeX Live 2021/MacPorts).

SHA-256 of `paper/main.pdf`: `7da37a0e6f19983d4745e5d1f7fc451d655e48fb53f960622cf9a30166f2ce07`

This living PDF differs from the tagged one only in its title block, which now shows the DOI and the date of first release, and in its section "Release history". The tagged PDF has SHA-256 `50d3b322bb41e80329b59dbe8b8385e4cf471c182b167b32851d900ffe222e7c`, and `make paper` on the Zenodo archive reproduces it.
