# Verification

The evidence is the proof in the paper, the results and published data it cites, and the programs described here. The [review record](audit/README.md) says who read what. No independent human expert has examined the proofs.

## What the proof takes from elsewhere

The proof assumes the classification of finite simple groups, the second paper of the series, the Hall–Paige theorem for three points, and published data about the sporadic groups: their orders, subgroups, multipliers and automorphisms, generators for some of them, and collapsed adjacency matrices. The paper cites each source where it is used. The programs do not prove these data. A matching digest shows that a file is the one recorded here; it does not show that the matrices in it generate the group named.

## Programs that check the lists

`make inputs` downloads 71 published files, about 27 MB, and compares each one with the length and SHA-256 digest in [`verification/third-party.tsv`](verification/third-party.tsv). The files are not included in this repository. `make programs` then compiles and runs the checks one case at a time and never uses the network. It needs a POSIX shell, Ruby and `clang++` with C++17. The [guide](verification/README.md) describes the eight cases and the terms of the data.

| Run on 31 December 2026 | Result |
|---|---|
| Recorded run, one case at a time, about 330 seconds; output in [`verification/results/`](verification/results/) | 8 of 8 cases pass |
| Download of all 71 files into a clean copy, about one minute; the ATLAS files came from the primary server at Aachen | every length and digest matches |
| Repeat from a clean extraction of the committed files, on the same laptop, four cases at a time | 8 of 8 cases pass; output equal to the recorded output apart from times and the order of lines |

At the time of the download the ATLAS mirror at Queen Mary, University of London did not complete secure connections. The download step tries the primary server first and the mirror second.

**A fault found on Linux and repaired.** The first run on Linux ([52968953967](https://github.com/jeff-kline/generalized-hall-paige-all-groups/actions/runs/52968953967), Ubuntu 24.04) downloaded all 71 files and passed two cases, then stopped in the check for HN. Four certificates named orbits by their position in a list sorted by size alone, and the C++ libraries of macOS and Linux put orbits of equal size in different orders. The programs now keep equal sizes in a fixed order, and three of the four certificates are renumbered to match; the fourth needed no change. The lists are otherwise the same, and the programs check every row again. The old certificates fail on macOS at the same row once the order is fixed, which confirms the cause.

| Run of the repaired programs on 31 December 2026 | Result |
|---|---|
| macOS, Apple clang 21 with its own C++ library | 8 of 8 cases pass |
| macOS, GCC 16 with the GNU C++ library | 8 of 8 cases pass |
| Linux, Ubuntu 24.04, clang 18 with the GNU C++ library, after downloading the published files ([run 52971498239](https://github.com/jeff-kline/generalized-hall-paige-all-groups/actions/runs/52971498239)) | 8 of 8 cases pass |

In the two runs on macOS the output contains every line of the recorded output, apart from times. All these runs use the same programs, so they test the package and not the design of the programs.

## Programs that check the sizes

`make checks` runs three Python programs that need only the standard library. Set `PY` to choose the interpreter, for example `make checks PY=.venv/bin/python`. They were written from the paper's tables and rules and not from the programs above.

| Program | What it establishes |
|---|---|
| `check_masses.py` | for 18 groups, the listed double cosets add up to the order of the group |
| `check_orbits.py` | for Fi24′, J4 and Th, the listed orbits add up to the index of the subgroup; the multiplicities of the template |
| `check_objects.py` | numerical checks on the index constructions for the Baby Monster and the Monster, the orbit totals for these two and for Ly, Fi23, Co1, HN and Fi24′, and the bounds used for the classes 6A and 4A of the Monster |

No program checks the arguments that use the lists.

## Formal proofs in Lean

The Lean 4 files are in [`lean/`](lean/), with Lean and Mathlib v4.36.0. The [README](README.md#formal-verification) says which results they cover and what they assume. The [workflow](.github/workflows/lean.yml) builds them on every push to `main`, `lean` or a `lean-*` branch that touches `lean/` or the workflow. The run fails if Lean gives a warning, if a file contains `sorry`, `admit`, `native_decide` or a line beginning with `axiom `, if a declaration listed in `lean/HPAAudit.lean` is not reported, or if one uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The report does not show the hypotheses of a theorem. The README lists the published theorems that are assumed, the [Lean guide](lean/README.md) says what each theorem takes as given, and an AI reader compared this text with the Lean statements ([report](audit/lean-prose-check.md)).

[`evidence/lean-axioms.txt`](evidence/lean-axioms.txt) is the axiom report of a build on the author's laptop on 31 December 2026 (UTC). GitHub run [53011426142](https://github.com/jeff-kline/generalized-hall-paige-all-groups/actions/runs/53011426142) on commit cd9900b, the tip of the branch `lean` that this version merges, passed and gave the same report. Since that commit only the package version in `lean/lakefile.toml` and the text files in `lean/` have changed. `make lean` repeats the build and compares the report. It first downloads the compiled Mathlib, several gigabytes, unless it is already there.

## Files

`make verify` runs `make checks` and then checks the digest of each file listed in `MANIFEST.sha256`. The manifest covers every file of the repository except itself.

## Rebuilding the paper

`make paper` replaces `paper/main.pdf` with a rebuilt copy. It runs pdfLaTeX three times and fails if the last log reports an undefined reference, an overfull box or a request to run LaTeX again. The recorded compiler is pdfTeX 3.141592653-2.6-1.40.22 (TeX Live 2021/MacPorts).

SHA-256 of `paper/main.pdf`: `e7110cb7d1e9f9e768dfd1a3894c4d15eca74cd51304fa9809af1db63647178c`

This living PDF differs from the tagged one of version 1.1.0 only in its title block, which now shows the DOI, and in its section "Release history". The tagged PDF has SHA-256 `dc89abf734b7c1b62a928aeec92e72429b15eadc1f59b475241a97fe7d728627`, and `make paper` on the Zenodo archive reproduces it. For version 1.0.0, the tagged PDF has SHA-256 `500b516edbe759b300f0426a6c4ea210d87541abeb66b0b9122c92d30cf36b3f`, and `make paper` on the Zenodo archive of that version reproduces it.
