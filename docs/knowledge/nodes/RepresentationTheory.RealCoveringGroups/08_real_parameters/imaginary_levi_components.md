---
id: unitary_shimura.imaginary_levi_components
title: The Borel Factorization of the Real Imaginary-Parameter Levi
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.algebraic_imaginary_centralizer
  - unitary_shimura.cocharacter_conjugation
  - unitary_shimura.linear_pseudospherical_criteria
  - unitary_shimura.parabolic_compact_differential
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviComponents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviComponentFactorization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCompactCartan
  declarations:
    - Langlands.RealCoveringGroups.exists_borel_mul_identityComponent_algebraicExpCentralizer
    - Langlands.RealCoveringGroups.exists_borelPreimage_mul_identityComponent_of_coveringMap
    - Langlands.RealCoveringGroups.exists_originalRealLevi_borel_mul_identityComponent
    - Langlands.RealCoveringGroups.originalRealSubgroup_realPointsEquiv
    - Langlands.RealCoveringGroups.originalRealSubgroup_realPointsEquiv_apply
    - Langlands.RealCoveringGroups.originalRealSubgroup_realPointsEquiv_smooth
    - Langlands.RealCoveringGroups.originalLevi_ambient_compactCartan_and_components
    - Langlands.RealCoveringGroups.originalRealSubgroup_realDifferential_range
---

# The Borel Factorization of the Real Imaginary-Parameter Levi

Let $`G`$ be a smooth affine geometrically connected real algebraic group with geometrically maximal
split torus $`A`$. Suppose the differential image of $`A`$ is a split Cartan $`\mathfrak a`$. Let $`\theta`$
be an algebraic Cartan involution with compact real form, and $`B\subseteq G(\mathbb R)`$ a Borel
subgroup satisfying $`B\cap\theta(B)=A(\mathbb R)`$. Write $`K=G(\mathbb R)^\theta`$.

**Proposition.** For $`H\in\mathfrak a`$ with $`d\theta(H)=-H`$, set $`L=Z_G(\exp H)`$ and $`B_L=B\cap L(\mathbb R)`$. Then $`L(\mathbb R)=B_L L(\mathbb R)^\circ`$. For every covering homomorphism
$`p:\widetilde L\to L(\mathbb R)`$ of Lie groups one has $`\widetilde L=p^{-1}(B_L)\widetilde L^\circ`$.

**Proof.** Since $`\theta(\exp H)=(\exp H)^{-1}`$, the involution restricts to $`L`$ with
[[node:unitary_shimura.parabolic_compact_differential|compact real form]]. The
[[node:unitary_shimura.cocharacter_conjugation|split Cartan centralizer theorem]] gives smoothness
and geometric connectedness, and $`A`$ is
[[node:unitary_shimura.algebraic_imaginary_centralizer|geometrically maximal in the centralizer]].
Thus $`B_L\cap\theta(B_L)=A(\mathbb R)`$. By the
[[node:unitary_shimura.linear_pseudospherical_criteria|compact Cartan component theorem]], every
component of $`L(\mathbb R)`$ meets $`A(\mathbb R)\subseteq B_L`$. This gives the first equality and its
image under the centralizer inclusion. A path from $`p(x)`$ to $`B_L`$ in its component lifts from $`x`$
to a point of $`p^{-1}(B_L)`$, giving the second equality. $`\square`$

**Proposition.** Let $`p:H'\to G(\mathbb R)`$ be a smooth homomorphism of finite-dimensional real Lie
groups with finite kernel, and let $`W\subseteq\mathrm{Lie}(H')`$ be a linear subspace with
$`dp(W)=\mathfrak a`$. Then

$$
p^{-1}(B)\cap p^{-1}(K)=Z_{H'}(\langle\exp W\rangle)\cap p^{-1}(K).
$$

This applies in particular to the identity component of $`G(\mathbb R)`$ with $`W=dp^{-1}(\mathfrak a)`$.

**Proof.** On the fixed subgroup $`K`$ one has $`B\cap K=B\cap\theta(B)\cap K=A(\mathbb R)\cap K`$. The
[[node:unitary_shimura.cocharacter_conjugation|split-torus centralizer theorem]] identifies
$`p^{-1}(A(\mathbb R))`$ with $`Z_{H'}(\langle\exp W\rangle)`$. Taking inverse images gives the
equality. The inclusion of the open identity component has bijective differential and trivial
kernel. $`\square`$

The reference edition records the separate assertions. [borelCompactIntersection_comap_eq_exponentialCentralizer](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalLeviCompactCartan.lean#L39).
