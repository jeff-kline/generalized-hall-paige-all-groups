# A proof of the generalized Hall–Paige conjecture

Jeffery Kline

**Status: private draft for version 1.0.0. It is not a release candidate and not admitted.** AI reviews of the proofs are in progress ([record](audit/README.md)); no independent human expert has examined them. [Read the draft (PDF)](paper/main.pdf).

Label the corners of a triangle with elements of a finite group $G$. Each pair of corners then has a quotient, one label times the inverse of the other. Given $v$ points, can a collection of labelled triangles on them give every pair of points every element of $G$ exactly $t$ times? For three points and $t=1$ this is the problem of Hall and Paige, posed in 1955 and settled by Wilcox, Evans and Bray. For four or more points, Abel, Combe, Price and Palmer conjectured in 2009 that simple counting and parity conditions decide the answer. We prove their conjecture for every finite group. For example, five points with $t=1$ are possible exactly when three divides the order of $G$.

This is the third in a series of papers that proves the generalized Hall--Paige theorem. The first treated all sufficiently large groups, and the second every group without a sporadic composition factor. Here we treat the 26 sporadic simple groups, up to the Monster, and every group that has one of them as a composition factor. Many of the finite steps are checked by computer.

## What is new

The conjecture was known for all sufficiently large groups, without an explicit bound ([first paper](https://doi.org/10.5281/zenodo.25770756)), and for every finite group without a sporadic composition factor ([second paper](https://doi.org/10.5281/zenodo.25794205)). This paper adds:

- **the theorem for every finite group**, which is the principal result;
- constructions for each of the 26 sporadic simple groups, and for the groups in which copies of one of them are permuted and extended;
- general lemmas that turn a list of double cosets into labelled triples, including a template that combines double cosets of very different sizes.

The three-point case with $t=1$ is the Hall–Paige theorem of Wilcox, Evans and Bray. It is used here, not reproved. The proof also uses the classification of finite simple groups and published data about the sporadic groups.

## Checks

`make paper` builds the PDF with pdfLaTeX. `make checks` runs three short Python programs, written from the paper's tables and rules, that need only the standard library:

- `verification/check_masses.py`: for 18 groups, the listed double cosets add up to the order of the group;
- `verification/check_orbits.py`: for Fi24′, J4 and Th, the listed orbits add up to the index of the subgroup;
- `verification/check_objects.py`: the index constructions for the Baby Monster and the Monster, and the orbit totals for these two and for Ly, Fi23, Co1, HN and Fi24′.

These programs check sizes and index constructions. They do not check the lists of double cosets themselves.

The programs that verify the lists of double cosets will be added before the release candidate.

## License

GPL-3.0-only. See [LICENSE](LICENSE).
