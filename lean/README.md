# Lean formalization

Lean 4 proofs of parts of *A proof of the generalized Hall–Paige conjecture* (Lean v4.36.0, Mathlib v4.36.0). The files contain no `sorry`. Theorems that rest on published results take them as hypotheses. The [main README](../README.md#formal-verification) gives the coverage of each numbered result; this table names the theorems.

`HPT/` is the library of the second paper, unchanged. `HPA/` is new. `bash scripts/build.sh HPA` builds the project and fails on any warning. `HPAAudit.lean` prints the axioms used by 214 declarations. `scripts/gen_m11.py`, `scripts/gen_m11_facts.py` and `scripts/gen_ex.py` wrote the data files; the kernel checks the data.

| Statement in the paper | Lean | Coverage |
|---|---|---|
| Lemma "adding one simple group" | `HPA.add_type` | proved from explicit hypotheses: the published results quoted by the second paper, and all four constructions for the new group. It contains no construction for a sporadic group; M11 is below. |
| All finite groups | `HPA.all_groups_satisfy` | the same, with every new construction assumed |
| Lemma "shifting a list" through a cyclic central 2-group | `HPA.shift_two`, `HPA.shift_cyclic` | proved |
| Lemma "one cell gives a group table" | `HPA.Orbit.group_table`, `HPA.Orbit.group_table_graded` | proved, with the two-graded extension |
| Lemma "dividing repeated occurrences" | `HPA.Division.divide`, `HPA.Division.divide_of_hallPaige` | proved from a complete mapping on one edge of each row, or free cells; with the paper's hypothesis on the common kernels it assumes the Hall–Paige theorem |
| Lemma "matching after dividing the vertex groups" (used for Fi23, Ly, Co1, HN, Fi24', J4, Th, B and M) | `HPA.Biset.biset_any_edge`, `HPA.Biset.lcell_free` | proved |
| Lemma "seven rotations" | `HPA.Lift.eight_points_cycles`, `HPA.Lift.five_points_split`, `HPA.Lift.eight_points_split` | proved, for group elements |
| Lemma on free four-element cells | `HPA.four_cells` | proved for finite groups |
| Lemma "six states" (cited for Ly, HN, Fi24' and J4) | `HPA.Lift.five_points`, `HPA.Lift.eight_points_six` | proved, for group elements |
| Lemma "template with two exceptional spokes" | `HPA.Assemble.F_five_eight_of_packet`, `HPA.Assemble.F_five_eight_of_packet_centre` | proved, assuming the Hall–Paige theorem, from lists on the whole labelled parts and an invariance needed for the central lift |
| From lists to designs (the text after the lemma "orbits of patterns") | `HPA.Assemble.F_of_lists`, `HPA.Assemble.F_of_position_lists`, `HPA.Assemble.F_of_moving_patterns`, `HPA.Divided.F_of_divided_lists` | proved; for prime multiplicity followed by division it assumes the Hall–Paige theorem |
| Restoring the centre | `HPA.Assemble.F_of_lists_centre_position` | proved, with the invariance at one position only |
| What a new simple group must supply | `HPA.add_type_all_lists` | proved: designs on four and six points and lists (`HPA.ListData`) replace the assumed designs on five and eight points; the published results quoted by the second paper are still assumed, and no sporadic group supplies its lists here |
| Examples that satisfy the hypotheses | `HPA/Examples.lean`, `HPA/ExampleExchange.lean`, `HPA/ExampleDivided.lean` | small groups for the main general lemmas and for the exchange lemma (Sym(12)); none yet for the template, for `HPA.ListData` or for restoring the centre at one position |
| Lemma "orbits of patterns" | `HPA.Patterns.rows_of_moving_patterns` | proved, with the positions permuted; instead of saying that the group is admitted it gives the image and the kernel of its grade map |
| Lemma "affine division" | `HPA.AffineCells.exists_readings`, `HPA.AffineCells.aff_filling` | proved, assuming the Hall–Paige theorem |
| Lemma "two halves" | `HPA.Halves.full_list`, `HPA.Halves.fills_four_six` | proved |
| Lemma "exchanging two orbits" (cited for Fi24', Th and B) | `HPA.ExchangeCells.exchange_list_of_even`, `HPA.ExchangeCells.exchange_list` | proved; the paper's parity hypothesis uses the Hall–Paige theorem as an assumption |
| Proposition on the smallest sporadic groups, for M11 | `HPA.Mathieu11.four_six`, `HPA.Mathieu11.five_eight` | designs on four, five, six and eight points over M11, from the certificates in `verification/first14/`; assumes the published theorem for groups of order 2^a 3^b |
| The conjecture for M11 | `HPA.Mathieu11.satisfies` | proved; assumes the same theorem and the published reduction to four, five, six and eight points |
| Groups with M11 among their composition factors | `HPA.Mathieu11.add_M11_of_published` | proved: if the conjecture holds for a class of groups given by allowed simple factors, it holds with M11 allowed as well. Assumes the published results of the second paper and nothing about M11 |
| M11 is simple, has only inner automorphisms, and has no nontrivial perfect central extension by a 2-group | `HPA.Mathieu11.isSimple`, `HPA.Mathieu11.inner`, `HPA.Mathieu11.mult` | proved |
| Adding any simple group with tables like those of M11 | `HPA.SimpleTable.add` | proved from a two-colour and a six-colour table, the published results of the second paper, and two facts about the simple group (inner automorphisms, no perfect central extension by a cyclic 2-group). M11 is the only example here |
| The other 25 sporadic groups | none | not formalized |
| Theorem 1 of the paper | none | not formalized |
