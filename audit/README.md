# Review record

Reviews by AI systems, filed as they return. They are not independent expert peer review, and no independent human expert has examined the proofs. Except where the table says otherwise, each review reads the proof notes from which the paper is written, not the paper's own text. Each takes the named group data, the computer checks and the earlier theorems as given.

| Report | Covers | Result | Follow-up |
|---|---|---|---|
| [b-m.md](reviews/b-m.md) | the Baby Monster and the Monster | 27 steps pass, no gap | none needed |
| [six-state.md](reviews/six-state.md) | three general filling lemmas: two halves, six states, seven rotations | 25 steps pass, no gap | the paper states which auxiliary groups the seven-rotation argument covers |
| [first14.md](reviews/first14.md) | the assembly for the first fourteen groups, and the cases J3, McL and He | 24 steps pass, no gap | none needed |
| [fi22.md](reviews/fi22.md) | Fi22, the single-cell lemma and the affine division lemma | 29 steps pass, 1 gap | the gap (O7) is in an optional remark that no proof uses; the paper leaves it out. The proof for Co2 checks the missing condition directly |
| [th-j4.md](reviews/th-j4.md) | the Thompson group and J4 | 22 steps pass, no gap | none needed |
| [fi24.md](reviews/fi24.md) | Fi24′ and the lemma that exchanges two orbits (also used for Th) | 26 steps pass, no gap | none needed |
| [ly-co1-hn.md](reviews/ly-co1-hn.md) | Ly, Co1 and HN | 16 steps; 1 gap, repaired | the notes for HN did not say which 3-cycle is used, and some choices would not generate the symmetric group on five letters. The program uses (0 1 2), which does; the paper now names the four generators |
| [on-co2-fi23.md](reviews/on-co2-fi23.md) | O'N, Co2 and Fi23 | 15 steps pass, no gap | none needed |
| [mathieu-to-suzuki.md](reviews/mathieu-to-suzuki.md) | M11, M12, M22, M23, M24, J1, J2, HS, Ru, Co3 and Suz, read in the paper's own text with the checking programs | 18 steps pass, no gap | none needed |
| [paper-text.md](reviews/paper-text.md) | the text of Sections 2 to 4 of the paper, compared with the notes, the programs and their recorded output | 53 items pass, 2 minor gaps, both repaired | "left coset" corrected to "right coset" (no count depends on it); the end of the proof for HN now names the case of a single one-colour position |
| [prose-claims.md](reviews/prose-claims.md) | the title, abstract, introduction, computations, bibliography, README and records at commit 8829404, 187 items | no fault in the theorem, its conditions, the examples or the counts; 16 corrections to wording; some items marked unverified because they rest on outside sources | all 16 corrections made; the same reader checked the new wording and found no fault |
| [lean-prose-check.md](lean-prose-check.md) | for version 1.1.0: every sentence and table row about Lean in the paper, README, Lean guide, VERIFICATION.md, CORRECTIONS.md and the search for earlier Lean proofs, compared with the Lean statements; the reader did not check the proofs, which is the kernel's task | 11 findings on wording: three wrong, six misleading, two unclear | all 11 corrected by Claude; the same reader checked the new wording of ten, and the eleventh was a missing run number, since filled in |

Each of the 26 groups is covered by one of the first nine reviews and again by paper-text.md. No review reran the programs or checked the published group data at its source.

After these reviews two passages in the proof of the six-state lemma and two in the proof of the lemma on two halves were made more explicit, because the work on a Lean version showed that they could be misread, and the abstract was cut to its second paragraph. No statement or argument changed. The order of equal-sized orbits in three program files was also fixed, and three certificates were renumbered ([VERIFICATION.md](../VERIFICATION.md)). Claude made these late edits and checked them; no second reader has reviewed them.

For version 1.1.0 Claude added short explanations in Lemmas 3, 6, 30 and 34. The Lean work showed that these steps needed a reason. Codex checked them after the release and found no fault ([v1.1-lemmas.md](reviews/v1.1-lemmas.md)). It ran no programs.
