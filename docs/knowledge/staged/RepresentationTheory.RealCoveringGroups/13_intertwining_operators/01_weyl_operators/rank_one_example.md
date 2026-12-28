---
id: unitary_shimura.rank_one_example
title: The Rank-One Parameter Scaling and the Endpoint Radical
kind: example
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_weyl_operator
- unitary_shimura.weyl_operator_comparison
- unitary_shimura.hermitian_quotient
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Rank-one complementary-series example, p. 702; equations (13.1)-(13.2),
      pp. 736-737
generality:
  reviewed: true
  prompt: "Does the scalar calculation distinguish the finite Weyl calculation from the analytic complementary-series assertion?"
  verdict: "Only the rank-one factor and its endpoint kernel are calculated here. Identifying all unitary representations requires the separate analytic theorems."
tags:
- unitary-shimura
- abptv
---

# The Rank-One Parameter Scaling and the Endpoint Radical

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Rank-one complementary-series example, p. 702; equations (13.1)-(13.2), pp. 736-737. The paper gives the parameter scaling and the rank-one Weyl factor. The explicit endpoint-radical calculation below is an auxiliary linear-algebra consequence; it does not itself establish the complete analytic complementary series.

Let $`W=\lbrace1,s\rbrace`$ act on a Hermitian space $`E=E_+\oplus E_-`$,
where $`s`$ acts by $`+1`$ on $`E_+`$ and $`-1`$ on $`E_-`$.
Assume $`E_-\ne0`$. For the metaplectic double cover of
$`SL(2,\mathbb R)`$, use the root coordinate in which
$`x=\langle\nu,\alpha^\vee\rangle`$. Then the
[[node:unitary_shimura.rank_one_weyl_operator|rank-one factor]] is

$$
A_{\sigma,2}(s,x)
=I_{E_+}\oplus\frac{1-2x}{1+2x}I_{E_-}.
$$

The associated linear parameter is $`2x`$, so this equals the linear
rank-one factor at $`2x`$, in agreement with
[[node:unitary_shimura.weyl_operator_comparison|the parameter comparison]].

For a real dominant parameter $`x\geq0`$, the denominator is positive.
The factor is therefore positive semidefinite exactly when
$`0\leq x\leq1/2`$. At $`x=1/2`$, it is the orthogonal projection
onto $`E_+`$, with kernel $`E_-`$. If $`E_+\ne0`$, the form on the
quotient by that kernel is positive definite. This is an explicit instance
of [[node:unitary_shimura.hermitian_quotient|the radical-quotient distinction]].
For $`x>1/2`$, every nonzero vector of $`E_-`$ has negative square.

This finite-dimensional calculation verifies the factor of two and the
endpoint behavior. To identify the complementary series of the group,
one must additionally identify the factor with the actual compact-type
intertwining operator and apply the invariant-form criterion. The complete
rank-one complementary-series sets are stated in [ABPTV, p. 702](https://doi.org/10.1090/S0894-0347-06-00530-3).
