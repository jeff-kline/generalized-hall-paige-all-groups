# The text about Lean, compared with the Lean statements

Report of an AI reader on the version 1.1.0 candidate at commit 7c35424, 31 December 2026 (UTC), as returned. What was done about each finding is in the [review record](README.md).

Verdict: no finding on the text about Lean remains open after the recheck at the end of this file.

**Skeptical read of the English about Lean on branch v1.1.** No edits, builds or downloads. The main problems are findings 1–6.

## Findings

**1. wrong. `README.md:58` and `lean/README.md:31`, `SimpleTable.add`: two hypotheses are left out.**
- README says: "proves the same for any finite simple group that has a two-colour and a six-colour table…, only inner automorphisms, and no nontrivial perfect central extension… For such a group the tables are a finite check."
- Lean (`HPA/AddTable.lean:721-743`) also assumes `(h4 : F 4 τ.D2) (h6 : F 6 τ.D2)`, which are designs on four and six points over the normalizer of `V2`. It also assumes `S` is nonabelian. For M11 the two designs come from the 2^a3^b theorem (`F_D h23`). For a general `S` they are neither part of the tables nor a finite check of them.
- Replacement: "`HPA.SimpleTable.add` proves the same for a nonabelian finite simple group that has a two-colour and a six-colour table like those of $M_{11}$, designs on four and six points over the normalizer of the two-colour subgroup, only inner automorphisms, and no nontrivial perfect central extension by a cyclic $2$-group. The tables are a finite check."
- In the `lean/README` row, add "designs on four and six points over the normalizer of the two-colour subgroup".

**2. wrong. `lean/README.md:33`: "Theorem 1 of the paper | none | not formalized".**
- `README.md:46` says "partial". That is correct: `HPT.admissible_of_design` gives necessity, and `add_M11_of_published` gives the M11 case of sufficiency.
- Replacement: "| Theorem 1 of the paper | `HPT.admissible_of_design`, `HPA.Mathieu11.add_M11_of_published` | partial: necessity; sufficiency only when every sporadic composition factor is M11, assuming published theorems and Theorem 1 of the second paper |"

**3. wrong. `VERIFICATION.md:47`: "GitHub run @@RUN@@."** This is an unfilled placeholder. Fill in the run number, or delete the sentence until there is one.

**4. misleading. `lean/README.md:21`: "no sporadic group supplies its lists here".**
- `HPA.Mathieu11.listDataComp_M11` (`HPA/M11Class.lean:125`, in the axiom report) supplies lists for M11^d ⋊ N. It uses `ListDataComp`, the trivial-centre variant, not `ListData`, and `add_M11` rests on those lists.
- Replacement: "…are still assumed. No sporadic group supplies `HPA.ListData` in this form; M11, whose multiplier is trivial, supplies the variant `HPA.ListDataComp` (`HPA.Mathieu11.listDataComp_M11`)."

**5. misleading. `lean/README.md:13` (and `README.md:50` for Lemma 6): Lemma 6 is not proved under the paper's hypothesis.**
- Paper: "If the common kernels of the two independent readings **chosen below** admit complete mappings, or the residual cells are free". The paper's proof does not use Hall–Paige.
- Lean (`HPA/DivisionHP.lean:244`) asks, in each non-free row, `∀ f g : U r 1 →* M p, Indep f g → HasCompleteMapping (f.ker ⊓ g.ker)`. That is **every** independent pair, at vertex 1 only, and it also assumes `HallPaige`.
- The other version, `divide`, asks for a complete mapping on an edge stabilizer `S`, or on `S × C`, which is a different condition.
- So "with the paper's hypothesis" is not exact, and "yes, assuming the Hall–Paige theorem" for Lemma 6 overstates.
- Replacement (lean/README): "proved from a complete mapping on one edge stabilizer of each row (or its product with a cyclic group), or free cells; or, assuming the Hall–Paige theorem, from complete mappings on the common kernels of every two independent readings at one vertex, which is stronger than the paper's hypothesis on the chosen readings"
- In `README.md`, move Lemma 6 to its own row: "yes, with the condition on the kernels changed (see the Lean guide)".

**6. misleading. `paper/main.tex:83`: "With that understanding Lean proves the general Lemmas 2, 3, …, 6, …".**
- Lemma 3 says "There is an admitted group R". Lean does not state that R is admitted, as `README.md:48` and `lean/README` both say. The paper gives no such exception.
- Lemma 6 has the difference in finding 5.
- Replacement, added after the list: "In Lemma~\ref{all:arrows} Lean describes the group $R$ by a map and does not state that it is admitted, and in Lemma~\ref{all:divide} its condition for complete mappings differs from ours."

**7. misleading. `lean/README.md:10`, `all_groups_satisfy`: "the same, with every new construction assumed".**
- `HPA/Assembly.lean:49-52` assumes `hSimple` (F 4 and F 6 for **every** nonabelian finite simple group, given smaller groups) and `hRes` (F 5 and F 8 for **every** `Shape` group). The second paper's cases are assumed too, not only the new ones.
- Replacement: "proved from the published results and, as hypotheses, the two simple and two residual constructions for every group that needs them, including those the second paper supplies"

**8. misleading. `README.md:57` and `lean/README.md:29`: the condition on the list is missing.**
- "suppose the conjecture holds for… a given list. Then it holds when $M_{11}$ is added."
- Lean also needs `hSuz` (the list contains every nonabelian simple group of order prime to three) and `hIso`, plus the published theorems. The README states the list condition only two bullets later, among "theorems assumed".
- Replacement: "…on a given list that contains the simple groups of order prime to three. Then, assuming the theorems listed below, it holds when $M_{11}$ is added to the list."
- In the `lean/README` row, "allowed simple factors" should read "allowed simple factors that include all of order prime to three".

**9. misleading. `lean/README.md:22`: "small groups for the main general lemmas and for the exchange lemma".**
- The `Example*.lean` files have no direct instance of `add_type`, `shift_two`/`shift_cyclic` (Lemma 4), `four_cells` (Lemma 5), `group_table` (Lemma 18), any eight-point theorem (Lemma 25, half of Lemma 24) or `add_type_all_lists`. This is from a search by name; indirect use would not show.
- Instances exist for `five_points`, `rows_of_moving_patterns`, `divide`, `aff_filling`, `biset_any_edge`, `fills_four_six`, `F_of_lists_centre`, the exchange lemma and divided lists.
- Replacement: "small groups for the five-point, pattern, division, affine-division, matching, two-halves, exchange and list theorems; none for Lemmas 4, 5 and 18, the eight-point theorems, the template, `HPA.ListData` or restoring the centre at one position"
- Outside the English asked about: the header comment of `HPA/Examples.lean:17-18` says no instance is built for `exchange_list`, but `ExampleExchange.lean` has one.

**10. unclear. `VERIFICATION.md:45`: "those were read by hand".** This suggests a human reader. `ADMISSION.md:12` shows the claims check as an AI reader and still open. Replacement: "The hypotheses are listed in the README; an AI reader compared them with the Lean statements."

**11. unclear. `audit/P1-RESCAN-v1.1.md:7` against `:10-14`:** "two projects on three points; see below", but three are listed. Replacement: "The hits for "HallPaige" are in projects on three points; see below". If only two of the three came from the code search, say so. The query "M11 Mathieu" also has no stated result.

## Checked and found correct

**Introduction, abstract, paper**
- The README introduction's last sentence, the "What is new" Lean bullet and the abstract's last sentence.
- `main.tex` "Formal verification", apart from finding 6:
  - The lemma list is all 13 numbered lemmas.
  - "Nothing about the group is assumed" holds.
  - The case of M11 in Proposition 7 includes the residual construction, through `five_eight_M11`.
- "Role of AI".
- "Release history": the four short explanations and the introduction reword match the diff against v1.0.0.

**README**
- No `sorry`, and `lean/HPT` is identical to the local copy of the second paper's library apart from its README.
- The axiom file has 214 lines for 214 listed declarations.
- The rows for Lemma 2; Lemma 3 (with its stated exception); Lemmas 4, 5, 18, 22, 24, 25, 26; Lemmas 19, 30, 34; Proposition 7; and the "no" row, whose numbering is complete.
- "96 double cosets", "one of the 26" and "25 other".
- `card_M11` (7920), `isSimple`, `inner`, `mult` (any 2-group), and `four_six`/`five_eight` with the 2^a3^b assumption say what the text says.
- The list of assumed theorems is complete for `add_type` and `add_M11_of_published`. It does not cover the constructions in findings 1 and 7.

**lean/README rows**
- Adding one simple group, shifting, group table, matching after division, seven rotations, four-element cells, six states.
- Template (both theorems), lists to designs, restoring the centre.
- Orbits of patterns, affine division, two halves, exchange.
- Proposition for M11, the conjecture for M11, the M11 group facts, the other 25 groups.
- The "cited for" lists for six states, matching and exchange match the `\ref`s.

**Other records**
- `CORRECTIONS.md` is consistent with the diff.
- The `VERIFICATION.md` description of the workflow and `make lean` matches `lean.yml`, `build.sh` and the Makefile.

## Not checked
- I did not build or run Lean, and trusted the committed axiom report.
- I read statements, not proofs. For the pattern, affine, exchange and template theorems I compared hypotheses at signature level and did not unfold every definition (`Moving.Data`, `ListOn`, `Fills`, `CircleList`, `Axis`, `CellList`).
- I did not check that the Lean M11 data equals the `.cert` files beyond the generator's header.
- I did not verify "most of which is not formalized" about the second paper, or the sources in its README.
- "The other groups have many more double cosets" I checked only against the paper's small-group table and a few later entries.
- I did not search the web for the priority rescan.
- Outside the Lean scope I noticed that `CITATION.cff` gives version 1.1.0 while the README citation section still gives 1.0.0.

## Recheck

The same reader checked the corrected passages at commit 7953eed on the same day. It reported findings 1, 2 and 4 to 11 resolved, and finding 3 open until the GitHub run ended; the run number has since been filled in. It asked for two more changes: the row for this report in the review record was out of date, and VERIFICATION.md said that the README lists the hypotheses of the Lean theorems, when it lists the published theorems assumed. Both were made. It did not check the rebuilt PDF or run any build. Its verdict: "the text about Lean is now accurate apart from the audit record row (A) and the small wording in VERIFICATION.md (B); the run number is still to be filled in."
