# The generalized Hall–Paige conjecture for groups without sporadic composition factors

Jeffery Kline

**Status: release candidate for version 1.0.0, not yet admitted.** The proofs were checked by process-separated AI reviews; no independent human expert has examined them. [Read the paper (PDF)](paper/main.pdf) · [Review record](audit/README.md) · [Release record](ADMISSION.md)

Take triples of points from a set of $v$ points, and label each point of a triple with an element of a finite group $G$. Labels $g_i$ and $g_j$ give the pair $i,j$ the quotient $g_ig_j^{-1}$. When can a collection of labelled triples give every pair of points every element of $G$ exactly $t$ times? On three points with $t=1$ this is the problem that Hall and Paige posed in 1955 and that [Wilcox](https://doi.org/10.1016/j.jalgebra.2008.11.033), [Evans](https://doi.org/10.1016/j.jalgebra.2008.09.028) and [Bray](https://doi.org/10.1016/j.jalgebra.2019.02.025) settled. For four or more points, [Abel, Combe, Price and Palmer](https://doi.org/10.1016/j.disc.2008.12.003) conjectured that simple counting and parity conditions decide the answer. This is the generalized Hall–Paige conjecture.

We prove it for every finite group that has no sporadic simple group among its composition factors, for all $v\ge4$ and $t\ge1$, with repeated triples allowed. The class contains every solvable group, every symmetric and alternating group, every finite simple group of Lie type, the Tits group, and every group built from these by repeated extension. No group in it is excepted, however small. For $t=1$, designs exist on four points exactly when $|G|$ is even, on five when it is divisible by three, on six when it is divisible by four, and on eight when it is divisible by six. Together with the author's earlier [theorem for large groups](https://doi.org/10.5281/zenodo.25770756), this leaves at most finitely many open cases, all with a sporadic composition factor.

If the result were false, a group of least order for which it fails would fail already for $t=1$ on four, five, six or eight points. It would have a normal subgroup of index prime to three that is, modulo a cyclic central $2$-group, a product of at most five copies of one simple group. We rule it out by dividing the simple group into double cosets of a well-chosen subgroup and filling them with triples whose quotients multiply to the identity. Some finite cases are checked by computer.

## What is new

Before this work the conjecture for four or more points was known for all abelian, supersolvable and odd-order groups, for groups of order $2^a3^b$, for solvable groups of order prime to three, and for a few nonsolvable groups, among them $A_5$ and $S_5$, with what lifting theorems give from these, such as the direct powers of $A_5$. It was also known for all sufficiently large groups, with no explicit bound.

- **The conjecture without a size condition (Theorem 1, principal result).** Let $G$ be a finite group of order $n$ with no sporadic composition factor, and let $v\ge4$ and $t\ge1$. A design exists if and only if $nt$ is even or $v$ is odd; $3$ divides $nt$ or $v\not\equiv2$ modulo $3$; and, when $n\equiv2$ modulo $4$, $t$ is even or $v\equiv0,1$ modulo $4$. Nothing is assumed about how the composition factors are put together.
- **Finitely many open cases (Corollary 2).** Together with the theorem for large groups, there are at most finitely many triples $(G,v,t)$, up to isomorphism of $G$, that satisfy the conditions and have no design. In any such triple $G$ has a sporadic composition factor.
- **The shape of a group of least order that fails (Propositions 7 and 13).** On four and six points it reduces to simple groups. On five and eight points it has a normal subgroup of index prime to three that is, modulo a cyclic central $2$-group, a product of one, two, four or five copies of a simple group.
- **Lemmas for reuse (Section 3).** They build designs over a group that permutes several simple factors from triples of double cosets in one factor, without assuming that the extension splits.

Not new: that the three conditions are necessary, the reduction to four, five, six and eight points when twelve divides the order and the Sylow $2$-subgroups are noncyclic, the lifting theorem for normal subgroups, and the matching argument for double cosets, which is due to Wilcox. Novelty is claimed only relative to the sources searched. See [the prior-work record](audit/P1-SEARCH-LOG.md).

## Earlier work

- **Three points.** [Hall and Paige](https://msp.org/pjm/1955/5-4/p06.xhtml) posed the problem in 1955. [Wilcox](https://doi.org/10.1016/j.jalgebra.2008.11.033) reduced it to the sporadic groups and the Tits group, and Evans and Bray completed the proof. We use their theorem throughout, and our use of double cosets follows Wilcox.
- **The conjecture.** [Abel, Combe, Price and Palmer](https://doi.org/10.1016/j.disc.2008.12.003) conjectured in 2009 that the necessary conditions are sufficient. [Abel, Combe, Nelson and Palmer](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p32) described this as a generalization of the Hall–Paige conjecture.
- **Classes of groups.** [Ge, Greig, Seberry and Seberry](https://doi.org/10.1007/s00373-007-0728-x) completed the abelian case. Abel, Combe, Nelson and Palmer settled [groups of odd order](https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p123.pdf), [supersolvable groups and solvable groups of order prime to three](https://doi.org/10.1007/s10623-012-9646-x) and [groups of order](https://doi.org/10.1016/j.disc.2017.07.023) $2^a3^b$. [Nelson](https://doi.org/10.1016/j.disc.2018.11.003) proved the induction theorems we start from and settled several nonsolvable groups, among them $A_5$ and $S_5$.
- **Large groups.** [Kline](https://doi.org/10.5281/zenodo.25770756) proved the conjecture for all sufficiently large groups by a probabilistic method. The present proof does not use that theorem; only Corollary 2 does.

## What the theorem does not say

- It says nothing about a group with a sporadic composition factor. We do not claim that checking the 26 sporadic groups would finish the conjecture.
- Corollary 2 gives no list of the remaining cases and no bound on their size.
- Repeated triples are allowed. The theorem does not say when a design without repeated triples exists.

## Computations

Some steps are finite checks, listed in Section 9 of the paper with the lemmas that use them. `make checks` runs all of them in about two minutes. The programs use only the Python standard library. [VERIFICATION.md](VERIFICATION.md) gives the details.

## Paper

The paper is [`paper/main.pdf`](paper/main.pdf), built from [`paper/main.tex`](paper/main.tex) with `make paper`.

## Citation

Jeffery Kline, *The generalized Hall–Paige conjecture for groups without sporadic composition factors*, version 1.0.0 (release candidate), 2026. See the [citation metadata](CITATION.cff) and [correction policy](CORRECTIONS.md).

## License

GPL-3.0-only; see [LICENSE](LICENSE). The paper itself (the `.tex` files and `main.pdf` in `paper/`) is also available under CC BY 4.0.
