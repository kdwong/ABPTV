---
id: unitary_shimura.lie_group_differential
title: The actual differential of a smooth Lie-group automorphism
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_involutions
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Is the differential the derivative of the actual automorphism, and is group
    involutivity retained in the Cartan comparison?
  verdict: The map and its inverse are smooth. The tangent bracket is the existing
    bracket from invariant vector fields; no independent derivative or bracket is
    supplied.
tags:
- lie-groups
- differentials
- cartan-involution
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupDifferential
  declarations:
  - Langlands.RealCoveringGroups.mfderiv_mulAut_map_lie
  - Langlands.RealCoveringGroups.mulAutDifferential
  - Langlands.RealCoveringGroups.mulAutDifferential_apply
  - Langlands.RealCoveringGroups.isGroupCartanInvolution_iff
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701; Cartan-intertwining discussion following (4.3), p.
      710
---

# The actual differential of a smooth Lie-group automorphism

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701; Cartan-intertwining discussion following (4.3), p. 710. The paper uses the differential of the actual Cartan automorphism. This auxiliary theorem proves bracket preservation and the comparison of the group and Lie algebra conditions. ABPTV does not state this general differential theorem separately.

Let $G$ be a real Lie group with a complete normed model space. Let
$\theta:G\to G$ be a group automorphism such that $\theta$ and
$\theta^{-1}$ are smooth. Write $\mathfrak g_0=T_1G$ with its usual
bracket defined by left-invariant vector fields.

**Theorem.** The actual derivative $d\theta_1$ is a Lie algebra
automorphism. In particular, for every $X,Y\in\mathfrak g_0$,
$$
d\theta_1[X,Y]=[d\theta_1X,d\theta_1Y].
$$
If $G$ is finite dimensional and $\mathfrak g_0$ is semisimple, then
$\theta$ satisfies the existing group Cartan-involution condition if and
only if $\theta^2=\operatorname{id}$ and $d\theta_1$ is a
[[node:unitary_shimura.cartan_involutions|Cartan involution]] of
$\mathfrak g_0$.

**Proof.** The chain rule applied to the two inverse compositions shows
that $d\theta_1$ is a linear isomorphism. Differentiating
$\theta\circ L_g=L_{\theta(g)}\circ\theta$ shows that the invariant field
associated to $X$ is carried to the invariant field associated to
$d\theta_1X$. Pullback by a smooth diffeomorphism preserves brackets of
vector fields. Evaluating that identity at the identity of $G$ proves
bracket preservation. The Cartan comparison then follows from the
chain-rule involutivity result and the identical Killing-form positivity
conditions. Group involutivity remains an explicit condition; it is not
deduced from the derivative on a possibly disconnected group. $\square$
