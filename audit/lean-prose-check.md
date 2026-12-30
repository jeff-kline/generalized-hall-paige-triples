# Check of the Lean statements and of the text about them

Verdict: no must-fix finding remains after three rounds.

Made on 30 December 2026 (UTC) by a fresh AI reader (Claude, a separate agent with no part in writing the Lean files or the text). The reader compared the statements of the Lean theorems behind the coverage table with the paper, and the draft text about Lean with both. It ran no build and did not audit the formal proofs; the Lean kernel checks those. The reports are given as returned, except that local folder names are removed. In them "R" is the draft of the README section, and "the drafts" are the texts added in version 1.1.0, and `paper.txt` is a plain-text copy of the paper that is not in the repository.

## First report

SHA-256 of the original: `e2a906a55775114ea783dc4f2f01c54aad64844ba4abd8ef498a5c6951f20184`

Fact check of the v1.1 drafts. I read statements against sources; no builds were run and nothing was edited. "R" = README-formal-verification.md, "Lean/" = lean/HPT/.

### MUST-FIX

**1. paper-changes.tex, item 3, "Role of AI, first two sentences"** (replacement: "...The Lean kernel checks the formal proofs; process-separated AI reviews compared the formal statements with this paper.")
paper/computations.tex:46-50: the second sentence being replaced is "Process-separated AI reviews checked the proofs and certificates; they are not independent expert peer review, and no independent human expert has examined the proofs." The replacement deletes that disclosure and the claim that AI reviews checked the paper proofs.
Replacement: "AI assisted the derivations, the computer verification, the formalization, the literature search and the exposition under the author's direction. Process-separated AI reviews checked the proofs and certificates, and compared the formal statements with this paper; they are not independent expert peer review, and no independent human expert has examined the proofs. The Lean kernel checks the formal proofs."
The "compared the formal statements" clause also needs a filed review: audit/reviews/ currently has no Lean review.

**2. R, Lemma 9** (cell "partial: the designs over groups of odd prime order, and the lift from the kernel"; bullet "Lean does not state the conclusion about a least counterexample.")
False. `least_failure` (Lean/Solvable.lean, after `exists_odd_normal`) concludes `∀ M : Subgroup G, M.Normal → M ≠ ⊤ → Even M.index` for a least failure, so there is no quotient of odd prime order. Its proof contains Lemma 9's conclusion as `hno`. Hypotheses: (a), (b) for odd-order normal subgroups and quotients, (d) groups 2^a3^b, (e), 3 ∣ |G|, FourSix G, and that proper quotients and normal subgroups satisfy the conjecture. In the paper, 3 ∣ |G| is already given at §2.4 (paper.txt:291-293).
Replacement cell: "yes, assuming published theorems (see below)". Bullet: "**Lemma 9.** `odd_prime_quotient` gives the designs on five and eight points, and `least_failure` concludes that every proper normal subgroup of a least counterexample has even index." Add under "Which result needs which": "Lemma 9 needs (a), (b), (e) and the groups of order 2^a3^b in (d)." `least_failure` is not among the 61 listed declarations; consider adding it to HPTAudit.lean (the count then changes).

**3. R, Lemmas 34/56/57/58 bullet**: "Each contains some of the families above."
False for Lemma 34: paper.txt:1400-1402 says "Exclude K = 1 with L simple", which excludes exactly the simple families listed. Lean does prove some cases of Lemma 34, but through `Linear.gl_quotient` with n = 2 (e.g. PGL_2(q), q ≡ 1 mod 12, five and eight points; Lean/LinearInduction.lean:625). Its proof also uses the unitary counterpart of Lemma 27 (Lean/Unitary.lean `free_cell`, `exterior_fills`).
Replacement: "Lemmas 56, 57 and 58 and the four propositions contain some of the families above. Lemma 34 excludes the simple groups; `Linear.gl_quotient` gives cases of it, such as PGL_2(q) with q ≡ 1 modulo 12."

**4. R**: "The rest needs the subgroup structure, automorphisms and Schur multipliers of the simple groups, and the classification of finite simple groups."
Overclaim. Several unformalized lemmas are combinatorial or linear-algebra lemmas that need none of these: Lemmas 18, 20, 22, 23, 24, 40 (paper.txt:556, 618, 698, 719, 764, 1686).
Replacement: "Most of the rest concerns particular families of simple groups and needs their subgroup structure, automorphisms and Schur multipliers; the classification of finite simple groups is also used. Some general lemmas of Sections 3 and 4 are not formalized either."

### MINOR

5. R, "Lemma 26 needs the solvable groups in (d) and `SuzukiData`." `suzuki_fillings` also assumes `¬ 3 ∣ Nat.card G` (Lean/Suzuki.lean). Replacement: "Lemma 26 needs the solvable groups in (d), `SuzukiData`, and that the order is prime to three."

6. R, Lemma 27 bullet: "The list of double cosets by the torus, and the normalizer in PSL_2(q), are not stated." This understates: `exterior_cell` (Lean/RankOne.lean) says exterior cells are exactly the fibres of the lower left entry, and `exterior_free` gives the two free coordinates, both in SL_2(q). The table cell omits both. Replacement: "`Line.exterior_cell` and `Line.exterior_free` describe the exterior double cosets of SL_2(q) by their lower left entry and show their two coordinates are free; the indexing by the torus, and the normalizer and freeness in PSL_2(q), are not stated."

7. R, Lemma 55 ("a version for GL_2(q)"; "is the version of Lemma 55 in the table"). `gl_exterior_fills`/`gl_exterior_classes` (Lean/PlaneGL.lean:64-72, 218) fill the class triples prescribed by three labels, not "any choice of three of them" as Lemma 55 does (paper.txt Lemma 55). Add: "It fills the triples of classes that three labels prescribe, not every choice of three cells."

8. R: "For PSL_2(q) with q≡13 modulo 24 Lean has the designs ... (`Line.projective_line_values`), but not on six." The assumptions are omitted (Lean/ProjectiveLine.lean:247-253). Append "assuming (a), (d) and (e)".

9. R: "Lean does not prove that these groups are simple, except PSL_2(q) for q≡1 modulo 12, where Mathlib does." Mathlib's `rank_two_simple` holds for every |F| ≥ 4; the repo only applies it for q ≡ 1 mod 12. Replacement: "Apart from PSL_2(q) with q≡1 modulo 12 (`Line.projective_line_simple`, from Mathlib), no simplicity statement is included."

10. R, Lemma 16: "The omitted sentences are the case of noncyclic Sylow 2-subgroups in Lemma 16, which is the Hall–Paige theorem". The sentence also needs that the preimage's Sylow 2-subgroup maps onto H_3's. Replacement: "...in Lemma 16, which the paper deduces from the Hall–Paige theorem".

11. R, Corollary 14 cell: "for a class of groups given by closure properties". Consider "...; that the groups named form such a class is not proved", so that the cell names the gap, as the bullet does.

12. paper-changes.tex §2 ("the results of Nelson and of Abel, Combe, Nelson and Palmer quoted in Section...") and the what-is-new bullet ("the conjecture for all solvable groups"): a reader cannot tell that solvable groups of order prime to three are assumed outright (h3' in `solvable_satisfies`), so Lean proves only the other solvable case. Suggested wording for the paper: "Assuming the Hall–Paige theorem, Nelson's reduction, and the known cases of groups of order 2^a3^b and of solvable groups of order prime to three, it proves ..."

13. paper-changes.tex §2: "For the linear groups with q≡1 (mod 12) the formal proof differs ... sorts the elements of GL_2(q)". SL_2(q) and PSL_2(q) in this range are proved by a torus template instead (Lean/SplitLine.lean:174, ProjectiveLine.lean:274). Replacement: "For SL_n(q) with n ≥ 3 and q≡1 (mod 12) ...". The same applies to R's "A different proof ... for linear groups".

### Checked and found right
- Theorem 1 row; necessity bullet (`admissible_of_design`, v ≥ 1, no assumption).
- Lemmas 3, 4, 5, 6, 10, 15, 17, 21: statements match or generalize the paper's.
- Lemma 16 and 19 cells (gaps named correctly; `Shape.injective` + `exists_components` cover the first two sentences of Lemma 19).
- Lemmas 11, 12, Propositions 7, 13, Corollary 8 cells.
- Lemma 26 cell (apart from item 5). Lemma 30 (q ≡ 1 mod 12 for four points, 1 mod 24 for six). Lemma 39 (q ≡ 1 mod 6).
- Props 29, 37, 41, 59 and Lemmas 56-58 "partial".
- Quoted row: 25, 38, 42, 44, 54, 62, 63, 65, 68, 70, 72, 74 are all given by citation. (Lemma 28, in the "no" row with "yes", is also mostly citation.)
- "No" row: apart from items 2 and 3, I found no Lean case or particular step. This rests on the statements and file headers, not on every helper lemma.
- All numbered results 1-75 appear in the table.
- "Which result needs which": Lemma 12 (a,b); Prop 7 (a,b,c, 2-groups); Lemma 11/Prop 13 (a,b,e, 2^a3^b); Cor 8 (all but e); Cor 14 (a-f + SuzukiData).
- Family list ranges and assumptions (a,d,e): solvable; SL_2 even q>2; SL_n n≥2 and q≡1 mod 12; central quotients and PSL_n n≥3; PSL_2 q≡1 mod 24; SU_3 q prime to six (= PSU_3 when q≡1 mod 6).
- `gl_quotient` sentence (n ≥ 2, every scalar quotient, A finite abelian).
- Definitions bullet; Suzuki bullet; Cor 14 bullet; published theorems (a)-(g) match the Lean hypotheses.
- 61 listed declarations; no `sorry`/`axiom`/`native_decide` found by grep; Lean and Mathlib v4.36.0; lean-README file descriptions and build.sh warning behaviour.
- what-is-new bullet and lean-README claim no more than the table (apart from item 12).
- paper-changes abstract sentence; the `\ref` labels point to the intended results (main, red:paired = Prop 7, red:residual = Prop 13, cl:linearbase).

### Not checked
The axiom output itself and the CI build (files to be added); whether the cited papers say what the paper attributes to them; the audit/README.md sentence beyond the current absence of a Lean review.

## Second report, on the changes made after the first

SHA-256 of the original: `2814c0818bb02b735b5cbbf5c857920061f3bd1e0e6b5af051f59dc51226afc2`

One dropped hypothesis to fix, plus one sentence that needs a filed record before release. Nothing else in the diff is false or overclaiming, and no disclosure was lost.

**1. README-formal-verification.md, Lemma 9 bullet**: "`odd_prime_quotient` gives the designs on five and eight points."
The edit dropped the condition on the normal subgroup. `odd_prime_quotient` (lean/HPT/OddPrime.lean:102-106) assumes F_3(N) and F_4(N), and F_5(N), F_8(N) when the index is not 3. `least_failure` (lean/HPT/Solvable.lean) also assumes 3 ∣ |G| and the four- and six-point designs for G.
Replacement: "**Lemma 9.** `odd_prime_quotient`: if a normal subgroup of odd prime index has the designs that the paper's proof uses, the group has designs on five and eight points. For a least counterexample of order divisible by three that has the four- and six-point designs, `least_failure` concludes that every proper normal subgroup has even index, so there is no quotient of odd prime order."

**2. paper-changes.tex, Role of AI**: "and one compared the formal statements with this paper"
This holds only once that review is filed. When I did the first review, audit/reviews/ in the Lean repo had no Lean statement review. File it before release, or drop the clause.

**Lemma 34, your departure: confirmed.**
- SL_2(q), q ≡ 1 mod 12, has the shape of Proposition 13 with L = G = SL_2(q), D = Z(L) of order 2, d = 1 and K = 1. L is not simple, so "Exclude K = 1 with L simple" does not exclude it. The paper's proof of Lemma 34 itself mentions the case where "L is the single linear double cover".
- PGL_2(q) has L = PSL_2(q) and K = C_2, so it is also a case.
- `Linear.special_linear` with n = 2 goes through `Line.split_line_satisfies` (lean/HPT/SpecialLinear.lean:529-531). `Satisfies` then gives five and eight points.
- `Linear.gl_quotient` with r = 0, A trivial and S all scalars gives five and eight points for PGL_2(q).

## What was done

- All four findings marked MUST-FIX and all nine marked MINOR in the first report were addressed. For Lemma 34 the text differs from the reader's proposal, and the second report confirms it.
- `least_failure`, `Line.exterior_cell` and `Line.exterior_free` were added to the list of audited declarations, which now has 64 entries.
- The condition named in the second report was restored in the reader's wording. This file is the review that report asks to be filed.

## Third round, on the release records

The same reader then checked the records of version 1.1.0 that mention Lean, and the paper's sections on formal verification, the role of AI and the release history. It reported no must-fix finding and four minor ones. Three were applied: in the search record and the release record, outside Lean projects are said to report proofs, because we did not build them; the release history says that version 1.0.0 contains every theorem and written proof; and this file and the review record say which Lean statements were compared. The fourth is about a passage that is not part of this version yet.
