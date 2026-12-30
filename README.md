# The generalized Hall–Paige conjecture for groups without sporadic composition factors

Jeffery Kline

**Status: version 1.1.0 admitted 2026-12-30 (UTC).** Tag [`v1.1.0`](https://github.com/jeff-kline/generalized-hall-paige-triples/releases/tag/v1.1.0), version DOI [10.5281/zenodo.25794205](https://doi.org/10.5281/zenodo.25794205), all versions [10.5281/zenodo.25775824](https://doi.org/10.5281/zenodo.25775824). The proofs were checked by process-separated AI reviews; no independent human expert has examined them. Admission is a release decision, not peer review. [Read the paper (PDF)](paper/main.pdf) · [Hexagon](https://hexagonmath.org/abs/2612.12306) · [Review record](audit/README.md) · [Release record](ADMISSION.md)

Take triples of points from a set of $v$ points, and label each point of a triple with an element of a finite group $G$. Labels $g_i$ and $g_j$ give the pair $i,j$ the quotient $g_ig_j^{-1}$. When can a collection of labelled triples give every pair of points every element of $G$ exactly $t$ times? Such a collection is a generalized Bhaskar Rao design with blocks of size three. On three points with $t=1$ this is the problem that Hall and Paige posed in 1955 and that [Wilcox](https://doi.org/10.1016/j.jalgebra.2008.11.033), [Evans](https://doi.org/10.1016/j.jalgebra.2008.09.028) and [Bray](https://doi.org/10.1016/j.jalgebra.2019.02.025) settled. For four or more points, [Abel, Combe, Price and Palmer](https://doi.org/10.1016/j.disc.2008.12.003) conjectured that simple counting and parity conditions decide the answer. This is the generalized Hall–Paige conjecture.

The author's [previous paper](https://doi.org/10.5281/zenodo.25770756) proved the conjecture for all sufficiently large groups, without an explicit cutoff. Here we prove it for every finite group, of any size, that has no sporadic composition factor. Repeated triples are allowed. The class contains every solvable group, every alternating group, every finite simple group of Lie type, and every group built from these by repeated extension. For $t=1$, designs exist on four points exactly when $|G|$ is even, on five when it is divisible by three, on six when divisible by four, and on eight when divisible by six. Together the two papers leave at most finitely many open cases, all with a sporadic composition factor.

A group of least order for which our theorem failed would have a normal subgroup of index prime to three that is, modulo a cyclic central $2$-group, a product of at most five copies of one simple group. We rule it out by dividing the simple group into double cosets and filling them with triples whose quotients multiply to the identity. Some finite cases are checked by computer, and parts of the proof are formalized in Lean 4 assuming published theorems.

## What is new

Before this work the conjecture for four or more points was known for all abelian, supersolvable and odd-order groups, for groups of order $2^a3^b$, for solvable groups of order prime to three, and for a few nonsolvable groups, among them $A_5$ and $S_5$, with what lifting theorems give from these, such as the direct powers of $A_5$. It was also known for all sufficiently large groups, with no explicit bound.

- **The conjecture without a size condition (Theorem 1, principal result).** Let $G$ be a finite group of order $n$ with no sporadic composition factor, and let $v\ge4$ and $t\ge1$. A design exists if and only if $nt$ is even or $v$ is odd; $3$ divides $nt$ or $v\not\equiv2$ modulo $3$; and, when $n\equiv2$ modulo $4$, $t$ is even or $v\equiv0,1$ modulo $4$. Nothing is assumed about how the composition factors are put together.
- **Finitely many open cases (Corollary 2).** Together with the theorem for large groups, there are at most finitely many triples $(G,v,t)$, up to isomorphism of $G$, that satisfy the conditions and have no design. In any such triple $G$ has a sporadic composition factor.
- **The shape of a group of least order that fails (Propositions 7 and 13).** On four and six points it reduces to simple groups. On five and eight points it has a normal subgroup of index prime to three that is, modulo a cyclic central $2$-group, a product of one, two, four or five copies of a simple group.
- **Lemmas for reuse (Section 3).** They build designs over a group that permutes several simple factors from triples of double cosets in one factor, without assuming that the extension splits.
- **Formal verification.** Lean 4 proves that the three conditions are necessary for every finite group. Assuming published theorems, among them earlier cases of the conjecture, it also proves the reduction in Propositions 7 and 13, and the conjecture for all solvable groups and for several families of linear and unitary groups. It does not prove Theorem 1. See [Formal verification](#formal-verification).

Not new: that the three conditions are necessary, the reduction to four, five, six and eight points when twelve divides the order and the Sylow $2$-subgroups are noncyclic, the lifting theorem for normal subgroups, and the matching argument for double cosets, which is due to Wilcox. Novelty is claimed only relative to the sources searched. See [the prior-work record](audit/P1-SEARCH-LOG.md).

## Earlier work

- **Three points.** [Hall and Paige](https://msp.org/pjm/1955/5-4/p06.xhtml) posed the problem in 1955. [Wilcox](https://doi.org/10.1016/j.jalgebra.2008.11.033) reduced it to the sporadic groups and the Tits group, and Evans and Bray completed the proof. We use their theorem throughout, and our use of double cosets follows Wilcox.
- **The conjecture.** [Abel, Combe, Price and Palmer](https://doi.org/10.1016/j.disc.2008.12.003) conjectured in 2009 that the necessary conditions are sufficient. [Abel, Combe, Nelson and Palmer](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p32) described this as a generalization of the Hall–Paige conjecture.
- **Classes of groups.** [Ge, Greig, Seberry and Seberry](https://doi.org/10.1007/s00373-007-0728-x) completed the abelian case. Abel, Combe, Nelson and Palmer settled [groups of odd order](https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p123.pdf), [supersolvable groups and solvable groups of order prime to three](https://doi.org/10.1007/s10623-012-9646-x) and [groups of order](https://doi.org/10.1016/j.disc.2017.07.023) $2^a3^b$. [Nelson](https://doi.org/10.1016/j.disc.2018.11.003) proved the induction theorems we start from and settled several nonsolvable groups, among them $A_5$ and $S_5$.
- **Large groups.** [Kline](https://doi.org/10.5281/zenodo.25770756) proved the conjecture for all sufficiently large groups by a probabilistic method. The present proof does not use that theorem; only Corollary 2 does.

## Formal verification

The Lean 4 proofs are in [`lean/`](lean/) and use the library Mathlib. The CI build compiles every Lean file there. The files contain no `sorry` (Lean's marker for a missing proof), and the [axiom report](evidence/lean-axioms.txt) for 64 listed declarations shows no axioms beyond Lean's three standard ones, `propext`, `Classical.choice` and `Quot.sound`.

Many of the formal theorems take published theorems as hypotheses. The paper quotes the same theorems. "Assuming" in the table refers to them, and the list below the table says which theorem needs which.

| Result | Proof in the paper | Formalized in Lean 4 |
|---|---|---|
| Theorem 1 (the conjecture) | yes | partial: the conditions are necessary for every finite group, and they suffice for some families of groups, assuming published theorems (see below) |
| Lemmas 3, 4, 5, 6, 10, 15, 17 and 21 | yes | yes |
| Lemmas 16 and 19 | yes | yes, except the last sentence of each |
| Lemmas 9, 11 and 12; Propositions 7 and 13; Corollary 8 | yes | yes, assuming published theorems (see below) |
| Corollary 14 | yes | yes, assuming published theorems, for a class of groups given by closure properties; that the groups named form such a class is not proved (see below) |
| Lemma 26 | yes | yes, assuming the structure of the Suzuki groups and a known case of the conjecture (see below) |
| Lemma 27 | yes | partial: the normalizer and the exterior double cosets in $\mathrm{SL}_2(q)$, and the fillings in both groups (see below) |
| Lemma 30 | yes | partial: four points for $q\equiv1$ modulo $12$ and six points for $q\equiv1$ modulo $24$, assuming published theorems |
| Lemma 39 | yes | partial: $q\equiv1$ modulo $6$, assuming published theorems |
| Lemma 55 | yes | partial: a version for $\mathrm{GL}_2(q)$ (see below) |
| Lemmas 34, 56, 57 and 58; Propositions 29, 37, 41 and 59 | yes | partial: some of the groups themselves, assuming published theorems (see below) |
| Lemmas 25, 38, 42, 44, 54, 62, 63, 65, 68, 70, 72 and 74 (facts about simple groups, quoted from the sources named there) | no | no |
| Lemmas 18, 20, 22, 23, 24, 28, 31, 32, 33, 35, 36, 40, 45, 46, 47, 49, 50, 51, 52, 60, 66 and 67; Propositions 43, 48, 53, 61, 64, 69, 71, 73 and 75; Corollary 2 | yes | no |

Lean checks the necessity of the conditions, the reduction of Section 2, half of the lemmas of Section 3, and the conjecture for the families listed below. Most of the rest treats particular families of simple groups and needs their subgroup structure, automorphisms and Schur multipliers; the last step uses the classification of finite simple groups. Some general lemmas of Sections 3 and 4 are not formalized either. Formalizing the rest was outside the budget for this release.

Some results marked "no" rest on lemmas that Lean does prove. A result is marked "partial" only when Lean proves a case of it or a step particular to it.

The [review record](audit/README.md) identifies which proofs the AI examiners checked. No independent human expert has examined them.

All names below are in the namespace `HPT`, and $q$ is a prime power.

- **Definitions.** `HasDesign (Fin v) G {3} t` says that a design on $v$ points over $G$ of multiplicity $t$ exists. `Admissible n v t` is the conjunction of conditions 1 to 3. `Satisfies G` says that every admissible pair $(v,t)$ with $v\ge4$ and $t\ge1$ has a design.
- **Necessity, with no assumption.** `admissible_of_design`: for every finite group and every $v\ge1$, the parameters of a design satisfy conditions 1 to 3.
- **Sufficiency for families of groups.** Lean proves `Satisfies G`, assuming (a), (d) and (e) below, for:
  - every finite solvable group (`solvable_satisfies`);
  - $\mathrm{SL}_2(q)$ for even $q>2$ (`Line.even_line_satisfies`);
  - $\mathrm{SL}_n(q)$ for $n\ge2$ and $q\equiv1$ modulo $12$ (`Linear.special_linear`), and every central quotient of it for $n\ge3$ (`Linear.central_quotient_satisfies`), among them $\mathrm{PSL}_n(q)$ (`Linear.projective_special_linear`);
  - $\mathrm{PSL}_2(q)$ for $q\equiv1$ modulo $24$ (`Line.projective_line_satisfies`);
  - $\mathrm{SU}_3(q)$ for $q$ prime to six (`Unitary.unitary_satisfies`), which is $\mathrm{PSU}_3(q)$ when $q\equiv1$ modulo $6$.

  For $\mathrm{PSL}_2(q)$ with $q\equiv13$ modulo $24$ Lean has the designs of multiplicity one on four, five and eight points (`Line.projective_line_values`), assuming (a), (d) and (e), but not on six. Apart from $\mathrm{PSL}_2(q)$ with $q\equiv1$ modulo $12$ (`Line.projective_line_simple`, from Mathlib), no statement that these groups are simple is included.
- **The published theorems assumed.** They are hypotheses of the theorems that need them.
  - (a) The Hall–Paige theorem: a finite group whose Sylow $2$-subgroups are trivial or noncyclic has a complete mapping. Lean assumes only the noncyclic case.
  - (b) The odd order theorem.
  - (c) Every finite simple group is generated by two elements.
  - (d) The conjecture for groups of order $2^a3^b$ and for solvable groups of order prime to three.
  - (e) Nelson's reduction: for a group of order divisible by three with noncyclic Sylow $2$-subgroups, multiplicity one on four, five, six and eight points is enough.
  - (f) The reduction of Abel, Combe, Nelson and Palmer: for a group of order prime to three with noncyclic Sylow $2$-subgroups, multiplicity one on three, four and six points is enough.
  - (g) The nonabelian simple groups of order prime to three are Suzuki groups, with the structure `SuzukiData`.
- **Which result needs which.** Lemma 12 needs (a) and (b). Proposition 7 needs (a), (b), (c) and the case of $2$-groups in (d). Lemmas 9 and 11 and Proposition 13 need (a), (b), (e) and the groups of order $2^a3^b$ in (d). Corollary 8 needs all but (e). Corollary 14 needs (a) to (f) and `SuzukiData` for the Suzuki groups. Lemma 26 needs the solvable groups in (d), `SuzukiData`, and that the order is prime to three.
- **Suzuki groups.** `SuzukiData` includes the division of the group into double cosets outside a point stabilizer. The paper derives this from Lemma 25 in the proof of Lemma 26; Lean assumes it.
- **Corollary 14.** `suzuki_class_satisfies` is stated for a class of finite groups closed under normal subgroups and quotients whose nonabelian simple members have order prime to three and the structure `SuzukiData`. Lean does not prove that the groups whose nonabelian composition factors are Suzuki groups form such a class. The case of solvable groups is proved separately (`solvable_satisfies`), assuming (a), (d) and (e). Solvable groups of order prime to three are part of assumption (d).
- **Lemma 9.** `odd_prime_quotient`: if a normal subgroup of odd prime index has the designs that the paper's proof uses, the group has designs on five and eight points. For a least counterexample of order divisible by three that has the four- and six-point designs, `least_failure` concludes that every proper normal subgroup has even index, so there is no quotient of odd prime order.
- **Lemmas 16 and 19.** The omitted sentences are the case of noncyclic Sylow $2$-subgroups in Lemma 16, which the paper deduces from the Hall–Paige theorem, and the independent change of inner automorphisms in Lemma 19.
- **Lemma 27.** `Line.linear_filling` and `Line.linear_filling_projective` fill any three exterior double cosets in $\mathrm{SL}_2(q)$ and $\mathrm{PSL}_2(q)$, for every $q$. In $\mathrm{SL}_2(q)$, `Line.exterior_cell` describes the exterior double cosets by their lower left entry, and `Line.exterior_free` shows that their two coordinates are free. The indexing by the torus, and the normalizer and the free coordinates in $\mathrm{PSL}_2(q)$, are not stated.
- **Lemmas 34, 56, 57 and 58; Propositions 29, 37, 41 and 59.** Each contains some of the families above, except that Lemma 34 leaves out the simple groups: there Lean has $\mathrm{SL}_2(q)$ and $\mathrm{PGL}_2(q)$ for $q\equiv1$ modulo $12$, the second by `Linear.gl_quotient`. Lean does not prove the conjecture for all the extensions of these groups, and of their powers, that the propositions also cover. For Lemma 56, `Linear.gl_quotient` also gives multiplicity one on four, five, six and eight points for every quotient of $\mathrm{GL}_n(q)\times A$ by scalars, with $n\ge2$, $q\equiv1$ modulo $12$ and $A$ finite abelian.
- **A different proof.** For $q\equiv1$ modulo $12$ the Lean proof for $\mathrm{SL}_n(q)$ and $\mathrm{PSL}_n(q)$ with $n\ge3$ is not the one in Lemma 56. The elements of $\mathrm{GL}_2(q)$ that move a point are sorted by determinant and lower left entry, and a design over the abelian group of these pairs fills them (`Line.gl_exterior_fills`). This replaces the paper's template. It is the version of Lemma 55 in the table: it fills the triples of classes that three point labels prescribe, not every choice of three double cosets as Lemma 55 does.

## What the theorem does not say

- It says nothing about a group with a sporadic composition factor. We do not claim that checking the 26 sporadic groups would finish the conjecture.
- Corollary 2 gives no list of the remaining cases and no bound on their size.
- Repeated triples are allowed. The theorem does not say when a design without repeated triples exists.

## Computations

Some steps are finite checks, listed in Section 9 of the paper with the lemmas that use them. `make checks` runs all of them in about two minutes. The programs use only the Python standard library. [VERIFICATION.md](VERIFICATION.md) gives the details.

## Paper

The paper is [`paper/main.pdf`](paper/main.pdf), built from [`paper/main.tex`](paper/main.tex) with `make paper`.

## Citation

Jeffery Kline, *The generalized Hall–Paige conjecture for groups without sporadic composition factors*, version 1.1.0, 2026, [doi:10.5281/zenodo.25794205](https://doi.org/10.5281/zenodo.25794205). All versions: [doi:10.5281/zenodo.25775824](https://doi.org/10.5281/zenodo.25775824). See the [citation metadata](CITATION.cff) and [correction policy](CORRECTIONS.md).

The paper is also deposited on Hexagon as [hexagon:2612.12306](https://hexagonmath.org/abs/2612.12306) under CC BY 4.0. Hexagon does not assign DOIs, so please cite the version DOI.

## License

GPL-3.0-only; see [LICENSE](LICENSE). The paper itself (the `.tex` files and `main.pdf` in `paper/`) is also available under CC BY 4.0.
