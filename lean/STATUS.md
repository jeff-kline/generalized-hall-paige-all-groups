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
| Lemma "template with two exceptional spokes" | `HPA.Packet.part_filling_five`, `HPA.Packet.part_filling_eight` | the arrangement of position parts, for one to five positions; no group labels |
| Lemma "orbits of patterns" | `HPA.Arrows.rows_of_design` and `card_R` | proved for any finite connected groupoid; not the construction of the groupoid from patterns, nor its order formula |
| Lemma "affine division" | `HPA.Affine.edge_cover`, `common_complement`, `translate_bijective` | the linear algebra; not the choice of functionals or the passage to cells |
| Lemma "two halves" | `HPA.Halves.full_list`, `HPA.Halves.fills_four_six` | proved |
| Lemma "exchanging two orbits" (cited for Fi24', Th and B) | `HPA.Exchange.exchange` | on labels only, with the matchings given as data; no group elements or cells |
| Theorem 1 of the paper | none | not formalized |
