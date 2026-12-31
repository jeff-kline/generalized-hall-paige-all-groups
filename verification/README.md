# Checking the finite inputs

Run these commands from the verification directory.

```sh
sh fetch.sh
sh run.sh all
```

The fetch step is the only step using the network. It reads the 71 entries of [third-party.tsv](third-party.tsv), fetches missing files and checks byte lengths and SHA-256 digests. For the ATLAS files it tries the primary server at Aachen, which offers HTTP only, and then the mirror in the table. A file is accepted only if its length and digest match. It refuses to replace a mismatched file. A reader with local copies can instead place them at the indicated paths. A changed upstream version requires obtaining the matching historical input. Keep the expected hashes fixed. The paths of the external inputs are listed in .gitignore.

The run step checks the distributed checker sources, certificates, local tables and input manifest against SHA256SUMS. It then verifies the external data for each selected case and compiles with assertions enabled. The programs run serially and keep per-process CPU limits. A failed check or compilation exits nonzero. A successful case ends with a PASS line. The recorded outputs in [results](results/) are for comparison only. Timings can change.

Use a POSIX shell, Ruby with the digest and JSON standard libraries, clang++ with C++17, and curl for fetching. The reference platform used Ruby 2.6.10 and Apple clang 21 on 64-bit little-endian macOS. Some checks rely on that word layout. Use a writable copy for temporary build directories. Allow several minutes for all cases on a comparable laptop.

For a single case use `sh run.sh NAME` with one of the following names.

| NAME | Evidence checked |
|---|---|
| first14 | Small models, Held incidence tables, coset ranks, support and product certificates through Suz |
| on-fi22-co2 | O'Nan, Fi22 and Co2 stabilizers, seeds and products |
| fi23-ly-co1-hn | Fi23 free actions, Ly and Co1 orbital data, Co1 axis witnesses and Harada–Norton product tables |
| fi24 | Pair and line actions, order bounds, products and moves |
| j4 | Published order arithmetic, fixed targets, adjacency and matching |
| th | Both axis actions, stabilizers, product and component witnesses |
| b | Baby Monster counts, object relations, packet multiplicities and trit template |
| m | Monster subdegrees, local bounds and index arithmetic |

These checks establish the finite assertions used in the paper, conditional on the cited group identifications. They do not construct full designs for the largest groups or check the proofs of the general lemmas. The verifiers sometimes find short witness words or check the existence of small matchings directly. The certificate-generation programs are omitted.

## External data and terms

The following sources are external to this distribution.

* **ATLAS**. The 70 generator and subgroup-word files come from the [ATLAS of Group Representations](https://brauer.maths.qmul.ac.uk/Atlas/). The mirror and hashes are from the [AtlasRep core catalogue](https://www.math.rwth-aachen.de/~Thomas.Breuer/atlasrep/atlasprm_SHA.json), version 2026-11-26, catalogue SHA-256 `de1e809c41b056b86ce053bd49e9c2256d4de5b568d2dc06c274203bdfe597b8`. Each input was matched to its TOC path and digest. The catalogue is provenance only and is not downloaded during replay. The [AtlasRep manual](https://docs.gap-system.org/pkg/atlasrep/doc/chap0.html) specifies GPL version 3 or later for the package. The [project page](https://www.math.rwth-aachen.de/~Thomas.Breuer/atlasrep/) credits the ATLAS data authors separately. No distinct redistribution licence for the raw files was identified in the catalogue or the project description. No licence for those files is asserted here.
* **Hoehler**. The [collapsed adjacency matrix database](https://www.math.rwth-aachen.de/~Ines.Hoehler/) by I. Höhler provides the GAP-readable CompleteDatabase for computation. The source page states no separate redistribution licence. The same file supplies the Ly, Co1, HN, Baby Monster and Monster tables.
* The character-table descriptions and other cited literature, including Breuer's Monster table, are references in the paper. The replay reads no additional files from those works.
