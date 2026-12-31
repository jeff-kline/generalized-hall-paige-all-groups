# Admission record

**Current verdict: ADMITTED.** Version 1.1.0, 31 December 2026 (UTC). Version 1.0.0 was admitted on the same day. Jeffery Kline. Independent expert review is pending. Admission under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) is a release decision. It does not certify correctness or priority, and it is not peer review.

## Version 1.1.0

31 December 2026 (UTC). This version adds Lean 4 proofs of parts of the paper, a section on them in the paper and in the README, and short explanations in Lemmas 3, 6, 30 and 34. No result changed. The title is unchanged. In the abstract only the last sentence changed; it now mentions Lean.

**Prose.** On 31 December 2026 (UTC) the author was shown the last sentence of the abstract, the section on formal verification in the paper, and the new bullet and the coverage table in the README, and directed that the version be pushed. The author then approved the release notes and the release.

| Gate | State | Evidence |
|---|---|---|
| P1 priority | pass, bounded | [Search for earlier Lean proofs](audit/P1-RESCAN-v1.1.md), 31 December 2026. The version makes no new claim of priority |
| A1 claims and proofs | pass, AI-reviewed | an AI reader compared the text about Lean with the Lean statements; its findings were addressed ([report](audit/lean-prose-check.md)). Codex checked the new explanations in four lemmas after the release and found no fault ([report](audit/reviews/v1.1-lemmas.md)) |
| R1 reproduction | pass | [VERIFICATION.md](VERIFICATION.md): the Lean files build on the laptop and on GitHub with the same axiom report. GitHub run [53026975353](https://github.com/jeff-kline/generalized-hall-paige-all-groups/actions/runs/53026975353) built the tagged commit on `main` before the tag. The programs are unchanged since version 1.0.0. The archive is recorded below |

**Publication.**
- GitHub published v1.1.0 on 31 December 2026 at 19:53 UTC. The annotated tag `v1.1.0` (tag object dafe3b6) points to commit 19b43d79fbaf036b3190f742bb1121375b2250c3. [Release](https://github.com/jeff-kline/generalized-hall-paige-all-groups/releases/tag/v1.1.0)
- Zenodo record 25846207: version DOI [10.5281/zenodo.25846207](https://doi.org/10.5281/zenodo.25846207), all versions [10.5281/zenodo.25835283](https://doi.org/10.5281/zenodo.25835283). Title, creator, version, date, license and concept record match, and both DOIs lead to this record. DataCite registered the version DOI at 19:53 UTC.
- The Zenodo file `jeff-kline/generalized-hall-paige-all-groups-v1.1.0.zip` (48589716 bytes, MD5 43ed41758d4359f2e61958745d9acb9b, SHA-256 894025e42f1f0bc8a5f55dfcad4bd3c4490d102d9ea4c7c10e6d97e63718bea7) is byte-identical to the GitHub `zipball/v1.1.0`, downloaded after the release.
- All eight program cases, `make verify` and `make paper` pass on the extracted Zenodo archive, and the PDF is byte-identical to the tagged one. The published input files were local copies with the recorded digests. The Lean files were not rebuilt from the archive; the GitHub run built the same files.
- Site entry: [updated for version 1.1.0](https://jeff-kline.github.io/#project-generalized-hall-paige-all-groups) on 31 December 2026 (UTC), site commit 951f801, with the author's approval.
- Hexagon deposit: [hexagon:2612.13341v2](https://hexagonmath.org/abs/2612.13341), submitted by the author on 31 December 2026 at 21:38 UTC as a new version of the deposit of version 1.0.0, and found listed at 21:53 UTC, CC BY 4.0, with the same subjects and MSC codes. Hexagon compiled it from the five `.tex` files in `paper/` at commit 084af36, unchanged. Hexagon's source download is byte-identical to the upload, and its text is identical to the living PDF apart from Hexagon's identifier stamp.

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
