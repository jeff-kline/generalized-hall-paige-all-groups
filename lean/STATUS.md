# Lean status (private draft)

`HPT/` is the library of the second paper, unchanged. `HPA/` is new. Checked by a local build and an axiom report on 31 December 2026: no `sorry`, no added axioms, no warnings; only `propext`, `Classical.choice` and `Quot.sound` are used.

| Statement in the paper | Lean | Coverage |
|---|---|---|
| Lemma "adding one simple group" | `HPA.add_type` | proved from explicit hypotheses: the published results quoted by the second paper, and all four constructions for the new group. **It contains none of the constructions for the sporadic groups.** |
| All finite groups | `HPA.all_groups_satisfy` | the same, with every new construction assumed |
| Lemma "shifting a list" through a cyclic central 2-group | `HPA.shift_two`, `HPA.shift_cyclic` | proved |
| Lemma "one cell gives a group table" | `HPA.Orbit.group_table` and the lemmas before it | proved without the two-graded extension |
| Lemma "dividing repeated occurrences" | `HPA.Division.divide_free` | special case: free cells, in coordinates, with independent readings assumed |
| Theorem 1 of the paper | none | not formalized |
