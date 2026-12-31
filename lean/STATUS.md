# Lean status (work in progress)

`HPT/` is the library of the second paper, unchanged. `HPA/` is new. Checked by a local build and an axiom report on 31 December 2026: no `sorry`, no added axioms, no warnings; only `propext`, `Classical.choice` and `Quot.sound` are used.

| Statement in the paper | Lean | Coverage |
|---|---|---|
| Lemma "adding one simple group" | `HPA.add_type` | proved from explicit hypotheses: the published results quoted by the second paper, and all four constructions for the new group. **It contains none of the constructions for the sporadic groups.** |
| All finite groups | `HPA.all_groups_satisfy` | the same, with every new construction assumed |
| Lemma "shifting a list" through a cyclic central 2-group | `HPA.shift_two`, `HPA.shift_cyclic` | proved |
| Lemma "one cell gives a group table" | `HPA.Orbit.group_table`, `HPA.Orbit.group_table_graded` | proved, with the two-graded extension |
| Lemma "dividing repeated occurrences" | `HPA.Division.divide`, `HPA.Division.divide_of_hallPaige` | proved from a complete mapping on one edge of each row, or free cells; with the paper's hypothesis on the common kernels it assumes the Hall–Paige theorem |
| Lemma "matching after dividing the vertex groups" (used for Fi23, Ly, Co1, HN, Fi24', J4, Th, B and M) | `HPA.Biset.biset_any_edge`, `HPA.Biset.lcell_free` | proved |
| Lemma "seven rotations" | `HPA.Lift.eight_points_cycles`, `HPA.Lift.five_points_split`, `HPA.Lift.eight_points_split` | proved, for group elements |
| Lemma on free four-element cells | `HPA.four_cells` | proved for finite groups |
| Lemma "six states" (cited for Ly, HN, Fi24' and J4) | `HPA.Lift.five_points`, `HPA.Lift.eight_points_six` | proved, for group elements |
| Lemma "template with two exceptional spokes" | `HPA.Assemble.F_five_eight_of_packet`, `HPA.Assemble.F_five_eight_of_packet_centre` | proved, assuming the Hall–Paige theorem, from lists on the whole labelled parts and an invariance needed for the central lift |
| From lists to designs (the text after the lemma "orbits of patterns") | `HPA.Assemble.F_of_lists`, `HPA.Assemble.F_of_position_lists`, `HPA.Assemble.F_of_moving_patterns` | proved for multiplicity one; not for larger multiplicity followed by division |
| Restoring the centre | `HPA.Assemble.F_of_lists_centre` | proved when the whole parts are invariant under an involution; the paper needs it at one position only |
| What a new simple group must supply | `HPA.add_type_all_lists` | proved: designs on four and six points and lists (`HPA.ListData`) replace the assumed designs on five and eight points; the published results quoted by the second paper are still assumed, and no sporadic group supplies its lists here |
| Examples that satisfy the hypotheses | `HPA/Examples.lean` | small groups for seven of the theorems; none yet for the exchange lemma, the template or `HPA.ListData` |
| Lemma "orbits of patterns" | `HPA.Patterns.rows_of_moving_patterns` | proved, with the positions permuted; instead of saying that the group is admitted it gives the image and the kernel of its grade map |
| Lemma "affine division" | `HPA.AffineCells.exists_readings`, `HPA.AffineCells.aff_filling` | proved, assuming the Hall–Paige theorem |
| Lemma "two halves" | `HPA.Halves.full_list`, `HPA.Halves.fills_four_six` | proved |
| Lemma "exchanging two orbits" (cited for Fi24', Th and B) | `HPA.ExchangeCells.exchange_list_of_even`, `HPA.ExchangeCells.exchange_list` | proved; the paper's parity hypothesis uses the Hall–Paige theorem as an assumption |
| Theorem 1 of the paper | none | not formalized |
