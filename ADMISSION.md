# Release record

**Current verdict: ADMITTED for version 1.0.0**, 30 December 2026 (UTC). Version 1.1.0 is a release candidate and is not yet admitted. Jeffery Kline. Independent expert review is pending. Admission under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) is a release decision. It does not certify correctness or priority, and it is not peer review.

## Version 1.1.0 (release candidate)

30 December 2026 (UTC). This version adds Lean 4 proofs of parts of the paper and a section on them in the paper and in the README. No theorem or proof in the paper changed. The title is unchanged. In the abstract only the last sentence changed; it now mentions Lean.

**Prose.** On 30 December 2026 (UTC) the author approved the new bullet in *What is new*, the README section on formal verification, the last sentence of the abstract, the paper's section on formal verification, its new text under Role of AI, and `lean/README.md`. The dated entry is kept with the release workspace.

| Gate | Status | Evidence and limits |
|---|---|---|
| P1 · Prior work and credit | PASS, bounded | [Rescan](audit/P1-RESCAN-v1.1.md), 30 December 2026. It found no earlier Lean proof on four or more points. Public Lean projects report proofs of the Hall–Paige theorem and the odd order theorem, which this version assumes. The version makes no new claim of priority. |
| A1 · Claims and evidence | PASS, AI-reviewed | A fresh AI reader compared the Lean statements behind the coverage table, and the text about Lean, with the paper: [reports and what was done](audit/lean-prose-check.md). Its findings were addressed. It did not audit the formal proofs; the Lean kernel checks those. Published theorems enter many of the formal results as assumptions, listed in the README. |
| R1 · Reproduction and archive | PENDING the tag | GitHub run [52726501632](https://github.com/jeff-kline/generalized-hall-paige-triples/actions/runs/52726501632) on 44d4d48 passed, with no warning from Lean, and its axiom report equals [`evidence/lean-axioms.txt`](evidence/lean-axioms.txt). `lean/` and `.github/` are the same in this version. The archive is checked after the tag. |

## Version 1.0.0

| Gate | Status | Evidence and limits |
|---|---|---|
| P1 · Prior work and credit | PASS, bounded | [Search record](audit/P1-SEARCH-LOG.md), 30 December 2026. In the sources searched we found no earlier theorem, apart from the author's asymptotic one, that covers all alternating groups or all simple groups of Lie type. Known lifting theorems already extend the case of $A_5$ to its direct powers. MathSciNet and zbMATH were not searched. |
| A1 · Claims and evidence | PASS, AI-reviewed | [Review record](audit/README.md). A fresh AI reader read the whole paper and found no gap; the verdict was INCOMPLETE, because the reader did not run the programs or consult every cited book. Claude read each section as it was finished and ran all ten programs, which pass. Several structural facts about groups of Lie type are quoted from books that no reviewer had at hand ([list](audit/reviews/source-checks.md)). The same reader then compared the abstract, the introduction and the README with the theorems ([report](audit/reviews/claims-check.md)); its findings are addressed. No independent human expert has examined the proofs. |
| R1 · Reproduction and archive | PASS | [Build and evidence](VERIFICATION.md), [citation](CITATION.cff), [correction policy](CORRECTIONS.md), [license](LICENSE) and [manifest](MANIFEST.sha256). The tag, the archive and the DOI are recorded below. |

**Obstacle and reach.** The conjecture was posed in 2009 by Abel, Combe, Price and Palmer; exact results for nonsolvable groups were limited to a few small groups and what known lifting theorems give from them. The obstacle is that a design must respect the way a group permutes and twists several copies of a simple group. The method of Section 3 handles this without assuming that extensions split. Its second use here is Corollary 2, which confines all possible failures of the conjecture to finitely many cases with a sporadic composition factor.

**Prose.** On 30 December 2026 (UTC) the author approved the title, the abstract, the introduction and the README as they stand at commit 56ef682. The dated entry is kept with the release workspace.

The archive route is the Zenodo GitHub integration. The author approved making the repository public on 30 December 2026 (UTC), before any tag.

**Publication.**
- GitHub published v1.0.0 on 30 December 2026 at 02:31 UTC. The annotated tag `v1.0.0` (tag object d5a72b5, tagger the author's GitHub noreply identity) points to commit 592a387d0ece93a68d44fd18a3d3cbea755e65e9. [Release](https://github.com/jeff-kline/generalized-hall-paige-triples/releases/tag/v1.0.0)
- Zenodo record 25775825: version DOI [10.5281/zenodo.25775825](https://doi.org/10.5281/zenodo.25775825), all versions [10.5281/zenodo.25775824](https://doi.org/10.5281/zenodo.25775824). Title, creator, version v1.0.0, date, license GPL-3.0 and status match, and both DOIs resolve. DataCite registered the version DOI at 02:31 UTC.
- The Zenodo file `jeff-kline/generalized-hall-paige-triples-v1.0.0.zip` (7825522 bytes, MD5 04a47cabbd17c9f8f51204619b9339cf, SHA-256 ce187ee974a454a36bd18e37616b06b6e97e3b3ad1da074cca13b4f90136c617) is byte-identical to the GitHub `zipball/v1.0.0`, downloaded after the release.
- The ten programs, the manifest check and `make paper` pass on the extracted Zenodo archive, and the PDF is byte-identical to the tagged one.
- Site entry: [published](https://jeff-kline.github.io/#project-generalized-hall-paige-triples) 30 December 2026 (UTC), site commit 32c74c5.
