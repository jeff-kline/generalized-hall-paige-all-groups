# Admission record

**Current verdict: ADMITTED for version 1.0.0. Version 1.1.0 is a release candidate and is not yet admitted.**

## Version 1.1.0 (candidate)

This version adds Lean 4 proofs of parts of the paper, a section on them in the paper and in the README, and short explanations in Lemmas 3, 6, 30 and 34. No result changed. The title is unchanged.

| Gate | State | Evidence |
|---|---|---|
| P1 priority | pass, bounded | [Search for earlier Lean proofs](audit/P1-RESCAN-v1.1.md), 31 December 2026. The version makes no new claim of priority |
| A1 claims and proofs | pass, AI-reviewed | an AI reader compared the text about Lean with the Lean statements; its findings were addressed ([report](audit/lean-prose-check.md)). The new explanations in four lemmas have had no second reader |
| R1 reproduction | open until the release is archived | [VERIFICATION.md](VERIFICATION.md): the Lean files build on the laptop and on GitHub with the same axiom report; the programs are unchanged since version 1.0.0 |

## Version 1.0.0

Admitted 31 December 2026 (UTC). Jeffery Kline. Independent expert review is pending. Admission under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) is a release decision. It does not certify correctness or priority, and it is not peer review.

| Gate | State | Evidence |
|---|---|---|
| P1 priority | pass | [audit/P1-SEARCH-LOG.md](audit/P1-SEARCH-LOG.md): no competing proof found in two searches on 31 December 2026 |
| A1 claims and proofs | pass | [audit/README.md](audit/README.md): eleven AI reviews complete, no open finding |
| R1 reproduction | pass | [VERIFICATION.md](VERIFICATION.md): the programs pass on macOS with two compilers and on Linux; the first run on Linux found a fault, which was repaired |

On 31 December 2026 the author approved the title, chose the abstract, was shown the introduction and README, and directed that the repository be made public.

**Publication.**
- GitHub published v1.0.0 on 31 December 2026 at 13:22 UTC. The annotated tag `v1.0.0` (tag object 43dbeee) points to commit fd41aa34ecd4cad8b044e6f1528a8bcd420cc013. [Release](https://github.com/jeff-kline/generalized-hall-paige-all-groups/releases/tag/v1.0.0)
- Zenodo record 25835284: version DOI [10.5281/zenodo.25835284](https://doi.org/10.5281/zenodo.25835284), all versions [10.5281/zenodo.25835283](https://doi.org/10.5281/zenodo.25835283). Title, creator, version, date and license match, and both DOIs resolve. DataCite registered the version DOI at 13:22 UTC.
- The Zenodo file `jeff-kline/generalized-hall-paige-all-groups-v1.0.0.zip` (47988537 bytes, MD5 5e558a7cc7c756e3f6d4914eeca65793, SHA-256 24a57238c61615ccec1a98776ae0d917bc409da3180d6176a16373e29811559a) is byte-identical to the GitHub `zipball/v1.0.0`, downloaded after the release.
- All eight program cases, `make verify` and `make paper` pass on the extracted Zenodo archive, and the PDF is byte-identical to the tagged one. The published input files were local copies with the recorded digests.
- Site entry: published on [jeff-kline.github.io](https://jeff-kline.github.io/#project-generalized-hall-paige-all-groups) on 31 December 2026 (UTC), site commit 4268ccb.
- Hexagon deposit: [hexagon:2612.13341v1](https://hexagonmath.org/abs/2612.13341), submitted by the author on 31 December 2026 at 14:05 UTC and published at 14:43 UTC, CC BY 4.0, subject math.CO with cross-list math.GR, MSC 05B05, 20D08, 20D60. Hexagon compiled it from the five `.tex` files in `paper/` at commit e255c74, unchanged. Hexagon's source download is byte-identical to the upload, and its text is identical to the living PDF apart from Hexagon's identifier stamp.
