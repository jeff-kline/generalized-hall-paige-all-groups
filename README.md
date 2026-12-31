# A proof of the generalized Hall–Paige conjecture

Jeffery Kline

**Status: version 1.1.0 is a release candidate and is not yet admitted. Version 1.0.0 was admitted 2026-12-31 (UTC).** Version 1.0.0: tag [`v1.0.0`](https://github.com/jeff-kline/generalized-hall-paige-all-groups/releases/tag/v1.0.0), version DOI [10.5281/zenodo.25835284](https://doi.org/10.5281/zenodo.25835284), all versions [10.5281/zenodo.25835283](https://doi.org/10.5281/zenodo.25835283). AI readers have checked the proofs; no independent human expert has examined them. Admission is a release decision, not peer review. [Read the paper (PDF)](paper/main.pdf) · [Hexagon](https://hexagonmath.org/abs/2612.13341) · [Review record](audit/README.md) · [Release record](ADMISSION.md)

This is the third in a series of papers that proves the generalized Hall–Paige theorem. The first treated all sufficiently large groups, and the second every group without a sporadic composition factor. Here we treat the 26 sporadic simple groups, up to the Monster, and every group that has one of them as a composition factor. Many of the finite steps are checked by computer, and parts of the proof are formalized in Lean 4 assuming published theorems.

## What is new

Label the corners of a triangle with elements of a finite group $G$. Each pair of corners then has a quotient, one label times the inverse of the other. Given $v$ points, can a collection of labelled triangles on them give every pair of points every element of $G$ exactly $t$ times? For three points and $t=1$ this is the problem of Hall and Paige, posed in 1955 and settled by Wilcox, Evans and Bray. For four or more points, Abel, Combe, Price and Palmer conjectured in 2009 that simple counting and parity conditions decide the answer. We prove their conjecture for every finite group. For example, five points with $t=1$ are possible exactly when three divides the order of $G$.

The conjecture was known for all sufficiently large groups, without an explicit bound ([first paper](https://doi.org/10.5281/zenodo.25770756)), and for every finite group without a sporadic composition factor ([second paper](https://doi.org/10.5281/zenodo.25794205)). This paper adds:

- **the theorem for every finite group**, which is the principal result;
- constructions for each of the 26 sporadic simple groups, and for the extensions of them that the induction needs;
- general lemmas that turn a list of double cosets into labelled triples, including a template that combines double cosets of very different sizes;
- Lean 4 proofs of the general lemmas and of the case of $M_{11}$, the smallest sporadic group, assuming published theorems. Lean does not prove the main theorem. See [Formal verification](#formal-verification).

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

## Formal verification

The Lean 4 proofs are in [`lean/`](lean/) and use the library Mathlib. `lean/HPT` is the library of the [second paper](https://github.com/jeff-kline/generalized-hall-paige-triples), unchanged; `lean/HPA` is new. The files contain no `sorry` (Lean's marker for a missing proof), and the [axiom report](evidence/lean-axioms.txt) for 214 listed declarations shows no axioms beyond Lean's three standard ones, `propext`, `Classical.choice` and `Quot.sound`.

Theorems from the literature enter as hypotheses of the Lean theorems. The axiom report does not show hypotheses; they are listed below.

| Result | Proof in the paper | Formalized in Lean 4 |
|---|---|---|
| Theorem 1 (the generalized Hall–Paige theorem) | yes | partial: the conditions are necessary for every finite group, and they suffice for the groups in which every sporadic composition factor is $M_{11}$, assuming published theorems and Theorem 1 of the second paper |
| Lemma 2 (adding one simple group) | yes | yes, assuming published theorems |
| Lemma 3 (orbits of patterns) | yes | yes, except that the group $R$ is described by the image and kernel of a map and is not stated to be admitted |
| Lemmas 4, 5, 18, 22, 24, 25 and 26 | yes | yes |
| Lemma 6 (dividing repeated occurrences) | yes | yes, assuming the Hall–Paige theorem, with a stronger condition than in the paper: complete mappings are asked for every choice of two independent readings at one vertex, not only for the readings chosen in the proof |
| Lemmas 19, 30 and 34 | yes | yes, assuming the Hall–Paige theorem |
| Proposition 7 ($M_{11}$, $M_{12}$ and $M_{22}$) | yes | partial: $M_{11}$, assuming published theorems |
| Propositions 8 to 17, 20, 21, 23, 27, 28, 29, 31, 32, 33, 35 and 36 (the other sporadic groups) | yes | no |

Lean covers the general lemmas and one of the 26 sporadic groups. The other groups have many more double cosets than $M_{11}$, which has 96 outside the chosen subgroup, or rest on published tables. Formalizing them was outside the budget for this release.

- **$M_{11}$.** `HPA.Mathieu11.M11` is a group generated by two permutations of eleven points. Lean proves that it has order 7920, is simple, has only inner automorphisms, and has no nontrivial perfect central extension by a $2$-group (`card_M11`, `isSimple`, `inner`, `mult`). It checks the lists of [`verification/first14`](verification/first14) in its kernel and obtains designs of multiplicity one on four, five, six and eight points (`four_six`, `five_eight`), assuming the case of groups of order $2^a3^b$.
- **Groups with $M_{11}$ as a composition factor.** `HPA.Mathieu11.add_M11_of_published`: suppose the conjecture holds for the finite groups whose nonabelian composition factors are on a given list, and the list contains the simple groups of order prime to three. Then, assuming the theorems named below, it holds when $M_{11}$ is added to the list.
- **Other simple groups.** `HPA.SimpleTable.add` proves the same for any nonabelian finite simple group that has a two-colour and a six-colour table like those of $M_{11}$, designs on four and six points over the normalizer of the subgroup used for the two-colour table, only inner automorphisms, and no nontrivial perfect central extension by a cyclic $2$-group. The tables are a finite check. $M_{11}$ is the only example worked out here.
- **The theorems assumed.** The Hall–Paige theorem; the odd order theorem; that finite simple groups are generated by two elements; the conjecture for groups of order $2^a3^b$ and for solvable groups of order prime to three; and the reductions to four, five, six and eight points and, for order prime to three, to three, four and six points. The [second paper's README](https://github.com/jeff-kline/generalized-hall-paige-triples#formal-verification) gives their sources. The groups without sporadic composition factors are Theorem 1 of that paper, most of which is not formalized.

The [Lean guide](lean/README.md) names the theorem behind each row.

## Citation

Jeffery Kline, *A proof of the generalized Hall–Paige conjecture*, version 1.0.0, 2026, [doi:10.5281/zenodo.25835284](https://doi.org/10.5281/zenodo.25835284). All versions: [doi:10.5281/zenodo.25835283](https://doi.org/10.5281/zenodo.25835283). See the [citation metadata](CITATION.cff) and [correction policy](CORRECTIONS.md).

The paper is also deposited on Hexagon as [hexagon:2612.13341](https://hexagonmath.org/abs/2612.13341) under CC BY 4.0. Hexagon does not assign DOIs, so please cite the version DOI.

## License

GPL-3.0-only; see [LICENSE](LICENSE). The paper itself (the `.tex` files and `main.pdf` in `paper/`) is also available under CC BY 4.0.
