# Review record

All reviews listed here were made by AI systems. No independent human expert has examined the proofs. Codex found the proofs and typeset Sections 2 to 8 of the paper. Claude wrote the opening, Section 9 and this record, edited the prose, and wrote most of the programs.

## Cold reading of the whole paper

One fresh Codex reader, 30 December 2026 (UTC), with no part in finding or checking the proof, read the whole paper in order at commit 39c0711: [report](reviews/cold-reading.md). The reader first examined the statement alone ([initial report](reviews/cold-reading-initial.md)). The report was condensed by the Codex session that wrote the proofs.

The verdict is INCOMPLETE. The reader found no gap, no counterexample and no circular step, and gives a table of the groups used in each induction step with the results that cover them. The verdict is not a full verification because the reader did not run the programs and could not consult every cited book.

| Finding | What was done |
|---|---|
| `check_alternating.py` did not require all the expected lists to be present | it now requires the seven blocks and their numbers of lists |
| `check_templates.py` would have accepted a missing design in two lists | it now requires two designs in each |
| `check_types.py` allowed more choices than the text of Lemma 31 describes | it now makes exactly the stated choice, and all 29 fields pass |
| two conventions for complete mappings | the introduction now uses the form used in Section 2 |

Since that commit the statements and proofs are unchanged. The changes are openings of sections, the section on the computations, the abstract, parts of the introduction, and citations.

## Check of the public claims

The same reader compared the abstract, the introduction and the README at commit 7e37ce4 with the theorems: [report](reviews/claims-check.md). It asked for missing conditions in the description of the matching step and of Nelson's reduction, and for a more exact description of a least counterexample and of Corollary 2. All were added. Codex, which wrote the proofs, asked for two further changes of wording, also made. The final wording of these sentences was checked by Claude, not by the reader. The abstract was later shortened, and now also names the designs and says what the author's previous paper proved. Claude compared that version with the theorems.

## Check of the Lean statements

A fresh AI reader, 30 December 2026 (UTC), compared the statements of the Lean theorems behind the coverage table, and the text about Lean in version 1.1.0, with the paper: [reports and what was done](lean-prose-check.md). It found no Lean statement that disagrees with the paper beyond the differences the README lists. Its findings, all on the wording of the text, were addressed. It did not audit the formal proofs; the Lean kernel checks those.

## Reading of each section

Claude, 30 December 2026 (UTC), read every section line by line as it was finished and rederived its steps: [report](reviews/section-reading.md). It found one slip, without effect on the result, which was corrected. This is a check by a participant in the release, not a cold review.

## Sources

[How the cited facts were checked](reviews/source-checks.md) says for each cited result whether the passage was read or was confirmed through another paper that quotes it. Several books were not available. [Additional checks](reviews/source-checks-codex.md) by Codex cover Nelson, Wilson, Taylor, and Nikolov and Segal, and the exceptional multipliers.

## Programs

Claude wrote nine of the ten programs from the statements in the paper, after Codex had found the data with other programs, which are not part of the release. Codex wrote `check_middle.py` together with the lists it checks, and Claude ran it. The cold reader asked for three stricter tests, which were added.

## Search of earlier work

Claude, 30 December 2026 (UTC): [search record](P1-SEARCH-LOG.md), in three rounds. We search for and credit papers and preprints (journals, arXiv, Hexagon, aiXiv), and repositories or archives devoted to a result that the searches we log can find. When we find an earlier result anywhere else, such as a note inside a larger repository, we credit it, say where it appears and how we found it. We do not undertake to search for such results, and our novelty statements do not cover them.

## Not covered

- The theorems quoted from the literature were taken as given. In particular the proof uses the classification of finite simple groups, the odd order theorem and the Hall-Paige theorem.
- The search programs that found the lists were not reviewed. The proof does not depend on them.
- MathSciNet and zbMATH were not searched.
