# A proof of the generalized Hall–Paige conjecture

Jeffery Kline

**Status: version 1.0.0 admitted 2026-12-31 (UTC).** Tag [`v1.0.0`](https://github.com/jeff-kline/generalized-hall-paige-all-groups/releases/tag/v1.0.0), version DOI [10.5281/zenodo.25835284](https://doi.org/10.5281/zenodo.25835284), all versions [10.5281/zenodo.25835283](https://doi.org/10.5281/zenodo.25835283). AI readers have checked the proofs; no independent human expert has examined them. Admission is a release decision, not peer review. [Read the paper (PDF)](paper/main.pdf) · [Hexagon](https://hexagonmath.org/abs/2612.13341) · [Review record](audit/README.md) · [Release record](ADMISSION.md)

This is the third in a series of papers that proves the generalized Hall–Paige theorem. The first treated all sufficiently large groups, and the second every group without a sporadic composition factor. Here we treat the 26 sporadic simple groups, up to the Monster, and every group that has one of them as a composition factor. Many of the finite steps are checked by computer.

## What is new

Label the corners of a triangle with elements of a finite group $G$. Each pair of corners then has a quotient, one label times the inverse of the other. Given $v$ points, can a collection of labelled triangles on them give every pair of points every element of $G$ exactly $t$ times? For three points and $t=1$ this is the problem of Hall and Paige, posed in 1955 and settled by Wilcox, Evans and Bray. For four or more points, Abel, Combe, Price and Palmer conjectured in 2009 that simple counting and parity conditions decide the answer. We prove their conjecture for every finite group. For example, five points with $t=1$ are possible exactly when three divides the order of $G$.

The conjecture was known for all sufficiently large groups, without an explicit bound ([first paper](https://doi.org/10.5281/zenodo.25770756)), and for every finite group without a sporadic composition factor ([second paper](https://doi.org/10.5281/zenodo.25794205)). This paper adds:

- **the theorem for every finite group**, which is the principal result;
- constructions for each of the 26 sporadic simple groups, and for the extensions of them that the induction needs;
- general lemmas that turn a list of double cosets into labelled triples, including a template that combines double cosets of very different sizes.

The three-point case with $t=1$ is the Hall–Paige theorem of Wilcox, Evans and Bray. It is used here, not reproved. The proof also uses the classification of finite simple groups and published data about the sporadic groups.

We found no earlier or competing proof of the full conjecture in the sources searched up to 31 December 2026. The [search log](audit/P1-SEARCH-LOG.md) lists them, and the two databases we did not search.

## Checks

`make paper` builds the PDF with pdfLaTeX. There are two sets of programs, described in [VERIFICATION.md](VERIFICATION.md).

**The lists used in the proof.** `make programs` runs C++ and Ruby programs that check the double cosets, the products and the lists for the sporadic groups. They start from 71 published data files, which are not included here: `make inputs` downloads them and compares each one with its recorded digest. The run takes about six minutes on a laptop. For Ly, the Baby Monster and the Monster the programs check published tables and counts, and compute no element of the group. The [guide](verification/README.md) lists the cases and the terms of the data.

**The sizes.** `make checks` runs three short Python programs, written from the paper's tables and rules and not from the programs above. They need only the standard library:

- `check_masses.py`: for 18 groups, the listed double cosets add up to the order of the group;
- `check_orbits.py`: for Fi24′, J4 and Th, the listed orbits add up to the index of the subgroup;
- `check_objects.py`: numerical checks on the index constructions for the Baby Monster and the Monster, and the orbit totals for these two and for Ly, Fi23, Co1, HN and Fi24′.

The programs take the published data as given. They check that lists have the stated properties, not the arguments that use the lists.

## Lean

Work on a Lean 4 version is in progress on the [`lean` branch](https://github.com/jeff-kline/generalized-hall-paige-all-groups/tree/lean) and is not part of version 1.0.0. So far it covers the general lemmas and the smallest of the 26 sporadic groups, $M_{11}$; some of these proofs assume published theorems. It does not cover the other 25 groups or the main theorem. The [status table](https://github.com/jeff-kline/generalized-hall-paige-all-groups/blob/lean/lean/STATUS.md) lists what is proved and what is assumed.

## Citation

Jeffery Kline, *A proof of the generalized Hall–Paige conjecture*, version 1.0.0, 2026, [doi:10.5281/zenodo.25835284](https://doi.org/10.5281/zenodo.25835284). All versions: [doi:10.5281/zenodo.25835283](https://doi.org/10.5281/zenodo.25835283). See the [citation metadata](CITATION.cff) and [correction policy](CORRECTIONS.md).

The paper is also deposited on Hexagon as [hexagon:2612.13341](https://hexagonmath.org/abs/2612.13341) under CC BY 4.0. Hexagon does not assign DOIs, so please cite the version DOI.

## License

GPL-3.0-only; see [LICENSE](LICENSE). The paper itself (the `.tex` files and `main.pdf` in `paper/`) is also available under CC BY 4.0.
