.PHONY: paper verify checks lean
PY ?= python3
PDFLATEX ?= pdflatex
SHA256 ?= $(if $(shell command -v sha256sum),sha256sum,shasum -a 256)
export TEXINPUTS = paper/:
export SOURCE_DATE_EPOCH = 1798632000
export FORCE_SOURCE_DATE = 1
export TZ = UTC

paper:
	@mkdir -p build
	@for iteration in 1 2 3; do $(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex || exit 1; done
	@grep -Ei 'undefined|overfull|rerun (to|latex)|label\(s\) may have changed|please \(re\)run' build/main.log; test $$? -eq 1
	cp build/main.pdf paper/main.pdf

checks:
	@for f in quotients types templates roles small alternating roots f4 rank_two middle; do echo "== $$f"; $(PY) -I verification/check_$$f.py || exit 1; done

verify: checks MANIFEST.sha256
	$(SHA256) -c MANIFEST.sha256

lean:
	@mkdir -p build
	cd lean && lake exe cache get && bash scripts/build.sh HPT
	cd lean && lake env lean HPTAudit.lean | grep . > ../build/lean-axioms.txt
	cmp build/lean-axioms.txt evidence/lean-axioms.txt && echo "MATCH: Lean axiom report equals evidence/lean-axioms.txt"
