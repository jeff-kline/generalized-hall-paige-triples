# Release record

**Current verdict: RELEASE CANDIDATE, not yet admitted.** Version 1.0.0, 30 December 2026 (UTC). Jeffery Kline. Independent expert review is pending. Admission under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) is a release decision. It does not certify correctness or priority, and it is not peer review.

## Version 1.0.0

| Gate | Status | Evidence and limits |
|---|---|---|
| P1 · Prior work and credit | PASS, bounded | [Search record](audit/P1-SEARCH-LOG.md), 30 December 2026. In the sources searched we found no earlier theorem, apart from the author's asymptotic one, that covers all alternating groups or all simple groups of Lie type. Known lifting theorems already extend the case of $A_5$ to its direct powers. MathSciNet and zbMATH were not searched. |
| A1 · Claims and evidence | PASS, AI-reviewed | [Review record](audit/README.md). A fresh AI reader read the whole paper and found no gap; the verdict was INCOMPLETE, because the reader did not run the programs or consult every cited book. Claude read each section as it was finished and ran all ten programs, which pass. Several structural facts about groups of Lie type are quoted from books that no reviewer had at hand ([list](audit/reviews/source-checks.md)). The same reader then compared the abstract, the introduction and the README with the theorems ([report](audit/reviews/claims-check.md)); its findings are addressed. No independent human expert has examined the proofs. |
| R1 · Reproduction and archive | PARTIAL | [Build and evidence](VERIFICATION.md), [citation](CITATION.cff), [correction policy](CORRECTIONS.md), [license](LICENSE) and [manifest](MANIFEST.sha256). There is no tag, archive or DOI yet. |

**Obstacle and reach.** The conjecture was posed in 2009 by Abel, Combe, Price and Palmer; exact results for nonsolvable groups were limited to a few small groups and what known lifting theorems give from them. The obstacle is that a design must respect the way a group permutes and twists several copies of a simple group. The method of Section 3 handles this without assuming that extensions split. Its second use here is Corollary 2, which confines all possible failures of the conjecture to finitely many cases with a sporadic composition factor.

**Prose.** On 30 December 2026 (UTC) the author approved the title, the abstract, the introduction and the README as they stand at commit 56ef682. The dated entry is kept with the release workspace.

The archive route is the Zenodo GitHub integration. The author approved making the repository public on 30 December 2026 (UTC), before any tag.
