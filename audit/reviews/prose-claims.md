# Confidential prose and claims review

Reviewed tree 8829404. Codex, GPT-6 family. Exact effort unavailable. Coverage is 187 numbered findings including all requested claims, the closing proof, each bibliography entry, each computation row, and each audit record. Repeated claims have their own locations. Headings and instructions with no factual claim are excluded.

This is a static comparison. I read the pinned texts, build and verification sources, input inventory, result files, and historical reports' scope and disposition metadata. No program was replayed, no digest recomputed, no network used, and no external publication independently authenticated. P1 and P2 below mean the local version 1.1.0 papers on large groups and on groups without sporadic composition factors. I assume the cited external facts, P2 and the mathematical case propositions for checking what follows from them. PASS denotes support at that level. UNVERIFIED identifies historical, provenance or primary-source claims beyond those materials. FIX identifies a mismatch or an unsupported inference. No defect identified here changes the three conditions or the statement of the theorem.

## Paper

| No. | Location | Claim | Assessment and evidence |
|---|---|---|---|
| 1 | main.tex 6,8,24 | Proof of generalized Hall–Paige | PASS under the stated assumptions. The title matches the triples conjecture in P2 and lines 42–49,79. |
| 2 | main.tex 6,26 | Jeffery Kline | PASS against CITATION.cff 8–10 and README 3. |
| 3 | main.tex 9,28 | Draft, date and version | PASS against ADMISSION 3, CITATION 2–5 and commit date. |
| 4 | main.tex 32 | Corner labels, quotient | PASS choosing one direction per pair. Reversal inverts the quotient, preserving uniformity. |
| 5 | main.tex 32 | Existence question | PASS for positive integral v,t with repetitions. For standalone clarity add “with repetitions allowed” as on line 40. |
| 6 | main.tex 32 | Three points, t=1, Hall–Paige | PASS by line 54 and P2 reductions 38–42. |
| 7 | main.tex 32 | 1955 question, Wilcox, Evans, Bray | PASS as reported by P2 main 44 and P1 introduction. Original publications unverified. |
| 8 | main.tex 32 | 2009 conjecture for v at least four | PASS as attributed in P2 main 46. Distinguish Nelson's every-multiplicity formulation as done on line 56. |
| 9 | main.tex 32 | Every finite group | PASS with v at least four, t positive and repetition as in line 40. |
| 10 | main.tex 32 | Five points iff 3 divides n | PASS. Five is odd, is 2 modulo 3 and is 1 modulo 4. Only test 2 restricts n. |
| 11 | main.tex 34 | Third in series | PASS P1, P2, present draft in date and subject order. |
| 12 | main.tex 34 | First covers sufficiently large groups | PASS P1 Theorem 1 at k=3, v greater than 3, allowing repetitions. |
| 13 | main.tex 34 | Second covers every group without sporadic factors | PASS P2 main 48–55 in the finite setting. |
| 14 | main.tex 34 | All 26 sporadics through the Monster | PASS first14 and next12 list 14 and 12 distinct types. See rows 89–94. |
| 15 | main.tex 34 | Every group containing a sporadic composition factor | PASS by iterating assembly 14–47 on allowed types. This includes arbitrary multiplicities of factors. |
| 16 | main.tex 34 | Many computer checks | PASS run.sh 32–74 and eight stored PASS endings. |
| 17 | main.tex 38 | Ten pairs cannot be partitioned into triangles | PASS since each triangle contributes three unordered pairs. |
| 18 | main.tex 38 | Labelled variant once per pair | PASS with a fixed direction on each physical pair per assembly 3–12. |
| 19 | main.tex 38 | 10n demands, three per triangle, 3 divides n | PASS in those directions. Counting both directions doubles both numbers. |
| 20 | main.tex 38 | No further condition for five | PASS row 10. |
| 21 | main.tex 40 | Positive integer parameters | PASS. Existence theorem imposes the extra v bound explicitly. |
| 22 | main.tex 40 | Labelled triple definition | PASS P2 main 42. |
| 23 | main.tex 40 | Ordered quotient convention | PASS assembly 3–6, including noncommuting products. |
| 24 | main.tex 40 | Design with repetitions and all distinct ordered pairs | PASS P2 main 42. One orientation determines the other. |
| 25 | main.tex 40 | GBRDs of block size three | PASS P1 definitions and P2 main 42. Ordinary pair index nt. |
| 26 | main.tex 43 | All finite G, v≥4, t≥1 integral, equivalence | PASS line 79 subject to the case proofs. No simplicity requirement on the design or group. |
| 27 | main.tex 45 | nt even or v odd | PASS point count nt(v−1)/2 integral, P2 reductions 26–29. |
| 28 | main.tex 46 | 3 divides nt or v is not 2 modulo 3 | PASS total count ntv(v−1)/6 integral, P2 reductions 26–29. |
| 29 | main.tex 47 | n twice odd implies t even or v is 0 or 1 modulo 4 | PASS sign in regular action gives even t(n/2) times the number of pairs, P2 reductions 29–33. No converse asserted separately. |
| 30 | main.tex 51 | Dependence only on order | PASS for fixed v,t in theorem range. Keep “for v≥4” explicit if quoting independently. |
| 31 | main.tex 51 | Four iff even | PASS test 1 alone restricts n at t=1. |
| 32 | main.tex 51 | Five iff divisible by three | PASS row 10. |
| 33 | main.tex 51 | Six iff divisible by four | PASS test 1 excludes odd n and test 3 excludes twice odd n. |
| 34 | main.tex 51 | Eight iff divisible by six | PASS tests 1 and 2 require 2 and 3 respectively, test 3 automatic. |
| 35 | main.tex 54 | Three-point design is a complete mapping | FIX literal identification forgets common right translation of each triple. Say “existence is equivalent to a complete mapping”. Normalize label three to 1, set x to quotient 12 and f(x) to quotient 13. Quotient 23 is x⁻¹f(x). P2 main 44. |
| 36 | main.tex 54 | Hall and Paige necessity and converse conjecture | PASS P2 main 44, reductions 38–42. Trivial Sylow allowed. |
| 37 | main.tex 54 | Wilcox reduction to 26 and Tits | PASS per P2 main 44. Primary wording unverified. |
| 38 | main.tex 54 | Evans and Bray completion, final case recorded by Bray et al. | PASS P2 main 44 and P1 introduction. |
| 39 | main.tex 56 | Abel, Combe, Price and Palmer attribution | PASS P2 main 46. |
| 40 | main.tex 56 | Generalization and later name by Abel, Combe, Nelson and Palmer | PASS P2 main 46 records both citations. Conjecture numbers 7 and 13 unverified at source. |
| 41 | main.tex 56 | Nelson formulation covers every multiplicity | PASS P1 following Theorem 1 and P2 main 46. Means positive multiplicities here. Preprint numbering unverified. |
| 42 | main.tex 56 | Abelian groups | PASS P2 main 60 and P1 earlier work credit Ge et al. with completing the case. |
| 43 | main.tex 56 | Odd-order groups | PASS P2 main 60 and reductions 43–46. |
| 44 | main.tex 56 | Supersolvable and solvable of order prime to three | PASS P2 main 60 and reductions 43–46. |
| 45 | main.tex 56 | Orders of form 2^a 3^b | PASS same sources. |
| 46 | main.tex 56 | A5 and S5 | PASS P2 main 60, also reflected in search log 13. |
| 47 | main.tex 58 | Third paper proves theorem with series | PASS row 11, with P1 contextual only. |
| 48 | main.tex 58 | First probabilistic, sufficiently large, no explicit bound | PASS P1 existence theorem and subsequent cutoff statement, local and global arguments, P2 main 62. |
| 49 | main.tex 58 | Second inducts over types without sporadics | PASS P2 assembly, starting with simple Suzuki groups of Lie type. |
| 50 | main.tex 58 | Finitely many possible failures with sporadic factors | PASS P1 bounds max(n,v,t) for potential exceptions, P2 main 64–69 specifies groups up to isomorphism. |
| 51 | main.tex 58 | Present paper removes these | PASS main 79. |
| 52 | main.tex 58 | Uses P2 theorem and reductions | PASS assembly 28–46 uses Theorem 1 and Propositions 7 and 13. |
| 53 | main.tex 58 | Does not use P1 | PASS as a proof-dependency claim. P1 supplies context and the finite-exceptions observation. |
| 54 | main.tex 61 | Simple cases alone insufficient | PASS for this reduction. P2 reductions 408–420 leaves extensions. |
| 55 | main.tex 61 | Repeated or mixed factors, permutations and outer actions possible | PASS e.g. direct products, permutation actions on components and extension by automorphisms when outer classes exist. No assertion every type has nontrivial outer group. |
| 56 | main.tex 61 | P2 handles these actions | PASS P2 assembly and assembly 49–70 here. |
| 57 | main.tex 61 | Add one allowed type at a time | PASS first14 2–7 and next12 1–5. |
| 58 | main.tex 61–63 | Two tasks, simple inputs F4 and F6 | PASS assembly 14–40 and P2 reductions 174–179. |
| 59 | main.tex 64 | Residual F5 and F8 extension hypotheses | FIX missing “with just one copy when the index is one”. Allow trivial centre explicitly. Compare assembly 20–25,180, P2 reductions 408–419, first14/arithmetic.rb restriction of k=1 to d=1. The underlying formal lemma has the condition. |
| 60 | main.tex 66 | Assembly and general lifting lemmas | PASS assembly 49–159 supplies the general tools subject to the local hypotheses. |
| 61 | main.tex 68 | Choose admitted H for each type | PASS per inside subgroups in first14 and next12, sometimes different for different inputs, e.g. Co1 next12 757–778. |
| 62 | main.tex 68 | Handle H by induction | PASS as a strategy with qualifications. He at six combines H with exterior cells, first14 311–327. Say “Usually labels in H are handled by induction.” |
| 63 | main.tex 68 | Outside falls into double cosets of a smaller group | FIX if “smaller” means strictly smaller than H. Several actions use H itself, e.g. Ly next12 653–665. Say “double cosets of H or one of its subgroups”. |
| 64 | main.tex 68 | Wilcox argument often gives full lists from a seed | PASS as qualified by “often”. Equal sizes and a complete mapping are essential in assembly 114–120 and P2 toolkit 30–44. Consider naming them. |
| 65 | main.tex 68 | Auxiliary group design assigns double cosets to triangles | PASS for the method in assembly 72–113. “Auxiliary group” alone is sharper since its order contains the potentially unbounded quotient order. |
| 66 | main.tex 68 | Smaller groups have checked tables | PASS first14 13–34 and run.sh 33–50, sometimes represented by seeds or support. |
| 67 | main.tex 68 | Tables would be too long | UNVERIFIED subjective feasibility. For a checkable statement say “For the largest groups we avoid such explicit lists.” |
| 68 | main.tex 68 | Involution classes, published counts and triangles for B and M | PASS next12 1560–1571,1620–1643,1700–1717,1751–1789. |
| 69 | main.tex 68 | Combining unequal sizes via two special spokes | PASS next12 1409–1463,1643,1821–1859. “New” and “needs” exceed the demonstrated method if read as absolute priority or necessity. Prefer “we give a template”. |
| 70 | main.tex 70 | CFSG, Hall–Paige, P2 dependencies and published group data | PASS assembly 28–46,114–120, first14 8–11 and next12 1–5. |
| 71 | main.tex 70 | Data cited where used | PASS with standing citations at starts of sections, supplemented e.g. next12 655,668,706,1162,1562,1701. Exact external locators unverified. |
| 72 | main.tex 79 | Necessity for every group | PASS rows 27–29. |
| 73 | main.tex 79 | Base class and P2 Theorem 1 | PASS P2 main 48–55. |
| 74 | main.tex 79 | Additions supply four required inputs | PASS first14 2–7, next12 1–5 and propositions using R(S). The narrower statement in assembly governs. |
| 75 | main.tex 79 | Each enlargement valid | PASS assembly 14–41 given the propositions. |
| 76 | main.tex 79 | All groups after 26 steps | PASS base permits every other type by definition, followed by all sporadics. CFSG used in underlying results. |
| 77 | main.tex 85 | AI assistance with derivations, verification, search, exposition under direction | UNVERIFIED process attestation beyond the review records. Retain as author's disclosure if confirmed. |
| 78 | main.tex 85 | Separate AI readers, inputs assumed | PASS historical audit scope metadata, conditional on named data and checker outcomes. |
| 79 | main.tex 85 | Programs check certificates | PASS for supplied certificates, e.g. verify.cpp and hncheck.cpp. Other programs check arithmetic or search witnesses. |
| 80 | main.tex 85 | No independent expert peer review | PASS for the described AI reports. |
| 81 | main.tex 85 | No independent human expert examination | UNVERIFIED author attestation. “To the author's knowledge” would clarify. |
| 82 | main.tex 85 | Repository records sources, reviews and dispositions | PASS as sources and references, not an archive of external inputs or all original proof notes. See verification/README 33–37 and audit/README 5–18. |

## Computations

Paths below are relative to verification unless stated otherwise.

| No. | Location | Claim | Assessment and evidence |
|---|---|---|---|
| 83 | computations.tex 2 | Computer checks of finite steps | PASS run.sh 33–74 and results. |
| 84 | computations.tex 2 | C++ and Ruby with certificates | PASS for first suite, including .cert files, tables, binary lists and support witnesses. |
| 85 | computations.tex 2 | Exact integers, permutations, matrices over field of order two | FIX incomplete field inventory. first14/small.cpp 15–26 multiplies 7 by 7 matrices modulo 11, first14/verify.cpp 51 uses them. Say “matrices over the fields of orders two and eleven”. Timing outputs are incidental. |
| 86 | computations.tex 2 | Each program checks a supplied table, distinct double cosets, actual products and all projections | FIX false universal. first14/arithmetic.rb expressly disclaims product checks. j4/jreg.cpp finds a matching. b/check.rb and m/check.rb check arithmetic. Say “For explicit coset lists, verifiers check distinctness, product witnesses and coverage in each role. Other checks establish support, find witnesses or verify counts.” |
| 87 | computations.tex 2 | Discovery history irrelevant | PASS accepted properties are checked or deduced separately, see first14.tex 36–40 and verification/README 29. |
| 88 | computations.tex 2 | About six minutes on a laptop | UNVERIFIED as measurement. Consistent with reported 330 seconds in VERIFICATION 15. Specify the recorded serial C++/Ruby run excluding downloads. |
| 89 | computations.tex 8 | Eight groups, degree at most 266 | PASS for ATLAS actions. M11, M12.2, M22.2, M23, M24, J1, J2.2, HS.2 have degrees 11,24,22,23,24,266,100,100 in third-party.tsv and first14.tex 107–111,152,191,214. |
| 90 | computations.tex 8 | Products, cosets and lists from permutations | FIX qualify J1. Its separate matrix model is identified with the degree-266 action by first14/iso.cpp 28 and results/first14.txt. verify.cpp uses the matrix model. checkoct, checkmath, checkj, hscheck also check products or support. Say “using permutation actions of degree ≤266, with an equivalent matrix model for J1”. |
| 91 | computations.tex 9 | J3, McL, He, Ru, Co3, Suz stabilizers, orbits and readings | PASS collectively for finite data. run.sh 40–50, checkodd, hesix, rucheck, rufree, cocheck, supcheck, sufree and incidences.rb. Results include Frattini indices, masks, line orbits and seeds. Prefer “data for choosing the readings” since some choices are mathematical, e.g. first14.tex 405–412. |
| 92 | computations.tex 10 | O'N, Fi22, Co2, HN partitions, lists for each part and stabilizer images | FIX “lists for each part” overstates direct checks. pcheck, free, special check O'N tables. fverify and cverify also use single seeds, e.g. Co2 orbit 23 gives a target pairing. hncheck checks thirteen tables, while the HN j=1 matching is proved in next12 970–979. Say “partitions, stabilizer data, and lists or seed and action data from which the remaining lists follow”. |
| 93 | computations.tex 11 | Fi23, Co1, Fi24′, J4, Th point or pair orbits, witnesses | PASS collectively for selected orbits. fi23.h and fi23.cpp check suborbits and commuting triangle, orbitals.rb and coco.cpp check orbits and axis witnesses, fi24/tester.h checks pairs, lines and moves, j4/orders.rb takes subdegrees as given and jreg.cpp checks orbit 4 and matching, thverify.cpp checks 236 and 37 orbits and component bounds. Say “selected orbits and witnesses” to avoid implying every J4 subdegree was independently generated. |
| 94 | computations.tex 12 | Ly, B, M integer identities and index counts | PASS orbitals.rb for Ly subdegrees and positive common counts, b/check.rb and m/check.rb for collapsed data, selected bounds, offsets and degree arithmetic. Index constructions chiefly concern B and M. |
| 95 | computations.tex 12 | No Ly, B or M element computed | PASS for the verification programs. Only CompleteDatabase and scalar or combinatorial data enter these steps. Other compiled programs in the shared case handle Fi23, Co1 and HN. Abstract elements used in proofs do not contradict this. |
| 96 | computations.tex 17 | External data assumed | PASS third-party.tsv, inputs.rb, first14.tex 8–11 and next12 1–5. |
| 97 | computations.tex 17 | Generators, words, ATLAS facts, collapsed matrices and cited tables as program inputs | FIX distinguish files read from facts used in prose. 70 ATLAS representation or word files and one Höhler database are read. Some constants and words are embedded. CTblLib, van Bon and Breuer identifications are proof premises, see verification/README 35–37. Say “The proof and checks rely on the following published data”. |
| 98 | computations.tex 17 | Digest shows publication identity | FIX digest establishes agreement with recorded value, contingent on trustworthy reference provenance. Say “The length and digest are checked against the recorded values.” |
| 99 | computations.tex 17 | Digest cannot establish generation | PASS group identification is an external premise even where local checks verify orders or isomorphisms. |
| 100 | computations.tex 19 | Short Python size programs | PASS check_masses, check_orbits and check_objects use exact arithmetic. |
| 101 | computations.tex 19 | Written independently from paper | UNVERIFIED authorship history. Separate implementations, no imports of checker code. Say “implement the paper's tables and rules separately in Python” if process cannot be confirmed. |
| 102 | computations.tex 19 | Coverage of all 26 | PASS for arithmetic totals. 18 masses plus Fi24′, J4, Th plus Ly, B, M, Fi23, Co1. check_objects also includes HN and Fi24′. HN and Fi24′ each counted once. |
| 103 | computations.tex 19 | Totals account for whole group | FIX precision. check_objects 138–149 checks B, M, Fi23 against fixed action degrees, not directly the group order. Others include index or mass tests. Say “For each group these sums match the stated group order or action degree.” Arithmetic does not establish disjointness. |
| 104 | computations.tex 19 | B and M offset lists rebuilt | FIX check_objects 68–98 builds explicit B lists on 3968055 objects. Lines 101–134 check doubling-orbit availability, capacity and line counts for the other B and M constructions. Say “reconstruct explicit offset lists where given and check orbit capacities and counts elsewhere”. |
| 105 | computations.tex 19 | Relation degrees and packet multiplicities | PASS numerical degrees in check_objects 94–134, pair totals 160–199, printed multiplicities check_orbits 44–52 versus next12 1442–1455. |
| 106 | computations.tex 19 | Python omits double-coset list verification | PASS no product witnesses, list files or group generators read. |

## Bibliography

For secondary comparisons PASS means local agreement only. Full primary metadata and remote link resolution remain unverified except for the two locally available manuscripts' own title blocks.

| No. | Location | Entry | Assessment and evidence |
|---|---|---|---|
| 107 | main.tex 88 | Hall and Paige | PASS P2 main 91, same title, year and pages. |
| 108 | main.tex 89 | Wilcox | PASS P2 main 92. |
| 109 | main.tex 90 | Evans | PASS P2 main 93. |
| 110 | main.tex 91 | Bray, Cai, Cameron, Spiga and Zhang | PASS P2 main 94. J4 table locator unverified. |
| 111 | main.tex 92–94 | Abel, Combe, Price, Palmer | PASS P2 main 95–97 including DOI. |
| 112 | main.tex 95–97 | Abel et al., 2-groups | PASS P2 main 98–100 including P32. |
| 113 | main.tex 98–100 | Abel et al., odd order | PASS P2 main 101–103. |
| 114 | main.tex 101–103 | Ge et al. | PASS P2 main 107–109. |
| 115 | main.tex 104–106 | Abel et al., supersolvable | PASS P2 main 110–112. |
| 116 | main.tex 107–109 | Abel et al., orders with primes 2 and 3 | PASS P2 main 113–115. |
| 117 | main.tex 110–112 | Nelson and preprint numbering | PASS P2 main 118–120. Locators expressly follow the preprint. |
| 118 | main.tex 113–114 | Kline, large groups | PASS P1 title block, version 1.1.0, 2026, DOI ending 25770756. |
| 119 | main.tex 115–116 | Kline, no sporadic factors | PASS P2 main 24–28,88, version 1.1.0, 2026, DOI ending 25794205. |
| 120 | main.tex 117 | CFSG reference | PASS P2 main 135. Treat as a reference to classification, not a claim this one volume proves it all. |
| 121 | main.tex 118 | ATLAS | PASS P2 main 134. Page 100 and individual headers unverified. |
| 122 | main.tex 119 | ATLAS of Group Representations | UNVERIFIED exact author list and v3 locator. Source family matches verification/README 35 and the 70 ATLAS URLs. Check credit against the cited site. |
| 123 | main.tex 120–121 | Höhler database | PASS author, host and topic match verification/README 36 and third-party.tsv 72. Exact database title unverified. |
| 124 | main.tex 122–123 | Breuer CTblLib version and examples collection | UNVERIFIED version, title and section 8.13 against primary text. Supply a direct versioned examples locator. |
| 125 | main.tex 124–125 | Breuer Monster table | UNVERIFIED title, URL and section 3 table 1. Confirm in the cited text. |
| 126 | main.tex 126–127 | van Bon | UNVERIFIED article details and page 392. Confirm against the original before treating the locator as verified. |

## README

| No. | Location | Claim | Assessment and evidence |
|---|---|---|---|
| 127 | README 1,3 | Title and byline | PASS rows 1–2. |
| 128 | README 5 | Private draft, neither candidate nor admitted | PASS ADMISSION 3–11 and CITATION 2. Actual hosting visibility unverified. |
| 129 | README 5 | AI reviews ongoing, no human expert | PASS outstanding claims check per ADMISSION 8. Human examination UNVERIFIED as in row 81. PDF exists at linked path. |
| 130 | README 7 | Label, quotient and existence question | PASS rows 4–5. Add “with repetitions allowed” and “positive integers v and t” for standalone scope. |
| 131 | README 7 | Three-point history | PASS rows 6–7. |
| 132 | README 7 | 2009 conjecture for four or more | PASS row 8. |
| 133 | README 7 | Proved for every group | PASS row 9 subject to theorem scope. |
| 134 | README 7 | Five-point criterion | PASS row 10. |
| 135 | README 9 | Third paper and first two results | PASS rows 11–13. |
| 136 | README 9 | 26 sporadics, all groups with such factors | PASS rows 14–15. |
| 137 | README 9 | Finite steps checked | PASS row 16. |
| 138 | README 13 | Earlier results and linked versions | PASS rows 48–50,118–119. |
| 139 | README 15 | Principal theorem | PASS main 42–49. |
| 140 | README 16 | Constructions for sporadics and extensions | FIX distinguish direct constructions for the residual extensions in assembly 20–25 from the general existence result for arbitrary extensions. Say “constructions for each sporadic simple group and the extensions required by the reduction”. |
| 141 | README 17 | Lemmas and unequal-size template | PASS assembly 72–120 and next12 1409–1463, with listed hypotheses. |
| 142 | README 19 | Classical theorem credited and used, CFSG, group data | PASS rows 36–38,70. No purported new proof of classical case. |
| 143 | README 21 | Search found no competing proof in searched sources | PASS as a bounded report per audit/P1-SEARCH-LOG 5–17. No inference of priority beyond that search. |
| 144 | README 21 | Search log lists sources and two inaccessible databases | FIX log 7 says MathSciNet and zbMATH were “not searched”. Inability unverified. Say “the two databases we did not search”. |
| 145 | README 25 | make paper, two sets described | PASS Makefile 10–25, VERIFICATION 9–30. |
| 146 | README 27 | make programs checks cosets, products and lists | PASS collectively, with arithmetic-only and witness cases as in rows 86,92–95. |
| 147 | README 27 | 71 external files omitted, fetched and checked | PASS third-party.tsv 2–72, 70 ATLAS and one database. Makefile 20–21, fetch.sh 6, inputs.rb 12–34 fetch missing files and validate all. The Git tree omits these paths. |
| 148 | README 27 | About six minutes | UNVERIFIED row 88. |
| 149 | README 27 | Ly, B and M counts, no elements | PASS rows 94–95. Say “check identities using published tables” to avoid implying validation of the tables themselves. |
| 150 | README 27 | Guide cases and terms | PASS verification/README 16–37 discusses provenance and limits on licence information. |
| 151 | README 29 | Three standard-library Python programs based on tables | PASS Makefile 16–17 and imports. Independent development UNVERIFIED row 101. |
| 152 | README 31 | 18 group masses | PASS check_masses 10–48,51–58. Fourteen initial types plus O'N, Co2, Fi22 and HN. Total includes inside subgroup or part in addition to exterior cosets. Say “including the inside part”. |
| 153 | README 32 | Fi24′, J4, Th indices | PASS check_orbits 18–42 uses lines, 2A, and both Thompson actions respectively, including base point. |
| 154 | README 33 | B and M constructions plus seven orbit totals | FIX qualify “numerical checks on the index constructions”, rows 103–105. All seven named totals occur in check_objects 136–149. |
| 155 | README 35 | Data assumed, listed properties checked, reasoning outside code | PASS at suite level. Counts and witnesses are also inputs to written arguments. |
| 156 | README 39 | GPL-3.0-only | PASS CITATION 10, LICENSE header and SPDX notices on Python checks. No extension to omitted inputs. |

## Verification and audit

| No. | Location | Claim | Assessment and evidence |
|---|---|---|---|
| 157 | VERIFICATION 3,7 | Proof, external dependencies, review record and published data | PASS rows 70–71,78–82,96. Human review history UNVERIFIED. For Hall–Paige specify t=1. |
| 158 | VERIFICATION 7 | Digest authenticates published file but cannot prove generation | FIX first clause as in row 98. Second clause PASS row 99. |
| 159 | VERIFICATION 11 | 71 files, about 27 MB, lengths, digests and absence | PASS row 147 and byte column consistent with rounded decimal size. No transfer measured. |
| 160 | VERIFICATION 11 | Serial offline compilation, prerequisites and eight-case guide | PASS Makefile 24–25, run.sh 6–75, inputs.rb 17–27. For portability mention mktemp, Ruby libraries, writable directory and 64-bit little-endian assumptions as in verification/README 14. |
| 161 | VERIFICATION 13–15 | Recorded run 8 of 8 | PASS all eight results/*.txt contain matching BEGIN and PASS lines. UNVERIFIED date and wall time from these files. Report as author-recorded. |
| 162 | VERIFICATION 16,18 | Four-way clean repeat, same machine and programs, matching output | UNVERIFIED no second transcript or comparison in the pinned tree. Retain as reported or supply timing and comparison record. Same-code repeat only tests packaging and repeatability, as stated. |
| 163 | VERIFICATION 22 | Three standard-library programs, PY selection and provenance | PASS Makefile 2,16–17 accepts PY. Historical independence UNVERIFIED row 101. |
| 164 | VERIFICATION 26 | 18 groups | PASS row 152 with inside contribution included. |
| 165 | VERIFICATION 27 | Three orbit inventories and template | PASS row 153 and check_orbits 44–52. |
| 166 | VERIFICATION 28,30 | Index constructions, totals, numerical bounds and verification scope | FIX restrict to numerical checks and specified bounds. check_objects 150–157 covers Monster 6A and 4A, not every bound used across seven groups. Totals PASS row 154. No program verifies the general deductions. |
| 167 | VERIFICATION 34 | make verify runs Python then checks listed digests | PASS Makefile 27–28. This target omits make programs. |
| 168 | VERIFICATION 34 | Manifest covers every file except itself | PASS for tracked paths by inspection of the tree and MANIFEST 1–233. No claim about ignored downloads or hash recomputation. |
| 169 | VERIFICATION 38 | make paper replaces PDF after three runs | PASS Makefile 10–14 for the default compiler and successful build. |
| 170 | VERIFICATION 38 | Fails on undefined, overfull or rerun messages | PASS for standard messages matching Makefile 13. Say “fails on the listed log patterns” for exact scope. |
| 171 | VERIFICATION 38 | Compiler version and distribution | UNVERIFIED no build log in tracked files. Keep as a reported environment. |
| 172 | VERIFICATION 40 | PDF SHA-256 | PASS matches MANIFEST 25 verbatim. File bytes not rehashed. |
| 173 | audit/README 3 | AI reports filed, no independent expert review | PASS historical report headers identify AI readers. No human expert examination UNVERIFIED as in row 81. |
| 174 | audit/README 3 | Notes by default, named data, checks and theorems taken as given | PASS per scope statements. Rows 15–16 specify TeX review. Reading source is consistent with assuming successful execution. |
| 175 | audit/README 7 | B and M, 27 passes | PASS b-m verdict 27/27, no gap under stated assumptions. |
| 176 | audit/README 8 | Three filling arguments, 25 passes, clarified scope | PASS six-state verdict. next12 417–435,515–521 restricts the seven-translation argument to the stated C3 sector and additional conditions. |
| 177 | audit/README 9 | Assembly and J3, McL, He, 24 passes | PASS first14 scope and verdict 24/24. |
| 178 | audit/README 10 | Fi22, 29 passes and one gap | PASS fi22 verdict 29/30, O7 separate aside. No unsupported general assertion used in the cited application. |
| 179 | audit/README 10 | Co2 verifies stronger condition | PASS next12 280–286, cverify.cpp 57–64 checks all nine joint images without repetition per representative. |
| 180 | audit/README 11 | Th and J4, 22 passes | PASS th-j4 scope and verdict 22/22. |
| 181 | audit/README 12 | Fi24′ and exchange lemma, 26 passes, Th reuse | PASS fi24 verdict 26/26 and next12 1373–1374. |
| 182 | audit/README 13 | Ly, Co1, HN, 16 steps and one repaired gap | PASS ly-co1-hn coverage and disposition. Its scope also included seven rotations. |
| 183 | audit/README 13 | Ambiguous three-cycle, correction and generation | PASS (234) would preserve the first pair. free5.h 26–27 and freemax.h 12 supply (012),(01),(23),(34). next12 868–873 explains generation via adjacent transpositions. |
| 184 | audit/README 14 | O'N, Co2 and Fi23, 15 passes | PASS on-co2-fi23 ends at 15 and records conditional pass with no gaps. |
| 185 | audit/README 15 | Eleven groups, 18 passes, paper and checker reading | PASS mathieu-to-suzuki scope and verdict 18/18 and 11/11. |
| 186 | audit/README 16 | Sections 2–4, 53 passes and two repaired wording gaps | PASS paper-text 70–84 and gap IDs 08 and 39. first14 41 now calls Vg a right coset, next12 987–991 covers one-colour positions. |
| 187 | audit/README 18 | Double coverage, no reruns or independent data checks, excluded prose | PASS by reported scope. The group sets number 2, 0, 3, 1, 2, 1, 3, 3, 11 in table order, all 26 distinct. paper-text 72–74 confirms repeat coverage and exclusions. “No review covered” is more directly supported than an assertion about all material readers may have seen. |
