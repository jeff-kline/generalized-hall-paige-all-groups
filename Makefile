.PHONY: paper verify checks inputs programs lean
PY ?= python3
PDFLATEX ?= pdflatex
SHA256 ?= $(if $(shell command -v sha256sum),sha256sum,shasum -a 256)
export TEXINPUTS = paper/:
export SOURCE_DATE_EPOCH = 1798718400
export FORCE_SOURCE_DATE = 1
export TZ = UTC

paper:
	@mkdir -p build
	@for iteration in 1 2 3; do $(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex || exit 1; done
	@grep -Ei 'undefined|overfull|rerun (to|latex)|label\(s\) may have changed|please \(re\)run' build/main.log; test $$? -eq 1
	cp build/main.pdf paper/main.pdf

checks:
	@for f in masses orbits objects; do echo "== $$f"; $(PY) -I verification/check_$$f.py || exit 1; done

# Downloads the published input files that are not already present, and checks every digest.
inputs:
	cd verification && sh fetch.sh

# Compiles and runs the C++ and Ruby programs one at a time; about six minutes. Never uses the network.
programs:
	cd verification && sh run.sh all

verify: checks MANIFEST.sha256
	$(SHA256) -c MANIFEST.sha256

# Downloads the compiled Mathlib (several GB) unless it is already there, builds the Lean files and compares the axiom report.
lean:
	@mkdir -p build
	cd lean && lake exe cache get && bash scripts/build.sh HPA
	cd lean && lake env lean HPAAudit.lean | grep . > ../build/lean-axioms.txt
	cmp build/lean-axioms.txt evidence/lean-axioms.txt && echo "MATCH: Lean axiom report equals evidence/lean-axioms.txt"
