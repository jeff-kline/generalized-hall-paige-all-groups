# Lean status (work in progress)

`HPT/` is the library of the second paper, unchanged. `HPA/` is new. Checked by a local build and an axiom report on 31 December 2026: no `sorry`, no added axioms, no warnings; only `propext`, `Classical.choice` and `Quot.sound` are used.

| Statement in the paper | Lean | Coverage |
|---|---|---|
| Lemma "adding one simple group" | `HPA.add_type` | proved from explicit hypotheses: the published results quoted by the second paper, and all four constructions for the new group. **It contains none of the constructions for the sporadic groups.** |
| All finite groups | `HPA.all_groups_satisfy` | the same, with every new construction assumed |
| Lemma "shifting a list" through a cyclic central 2-group | `HPA.shift_two`, `HPA.shift_cyclic` | proved |
| Lemma "one cell gives a group table" | `HPA.Orbit.group_table` and the lemmas before it | proved without the two-graded extension |
| Lemma "dividing repeated occurrences" | `HPA.Division.divide_free` | special case: free cells, in coordinates, with independent readings assumed |
| Lemma "matching after dividing the vertex groups" (used for Fi23, Ly, Co1, HN, Fi24', J4, Th, B and M) | `HPA.Biset.biset`, `HPA.Biset.lcell_free` | proved, with the complete mapping assumed on one named edge; the paper allows any of the three |
| Lemma "seven rotations" | `HPA.Rotations.eight_points`, `HPA.Rotations.eight_points_split` | both alternatives at eight points, on labels (cell, trit); not the passage to group elements, nor the five-point case as a separate statement |
| Lemma on free four-element cells | `HPA.four_cells` | proved for finite groups |
| Lemma "six states" (cited for Ly, HN, Fi24' and J4) | `HPA.SixState.five_points`, `HPA.SixState.eight_points` | five points for cells of the group of order three; eight points for order six; on labels (cell, trit, bit), not the passage to group elements |
| Lemma "template with two exceptional spokes" | `HPA.Packet.total_five`, `HPA.Packet.total_eight` and the lemmas before them | the counts only, for one to five positions; no lists or matchings |
| Lemma "orbits of patterns" | `HPA.Arrows.rows_of_design` and `card_R` | proved for any finite connected groupoid; not the construction of the groupoid from patterns, nor its order formula |
| Lemma "affine division" | `HPA.Affine.edge_cover`, `common_complement`, `translate_bijective` | the linear algebra; not the choice of functionals or the passage to cells |
| Lemma "two halves" | `HPA.Halves.full_list`, `half_list`, `prescribed_halves` | the full list and the matchings; not the colouring or the fillings on four and six points |
| Lemma "exchanging two orbits" (cited for Fi24', Th and B) | `HPA.Exchange.exchange` | on labels only, with the matchings given as data; no group elements or cells |
| Theorem 1 of the paper | none | not formalized |
