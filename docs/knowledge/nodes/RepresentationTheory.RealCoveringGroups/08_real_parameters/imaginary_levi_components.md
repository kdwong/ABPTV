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
    - Langlands.RealCoveringGroups.exists_originalRealLevi_connectedCover_of_algebraicLevi
    - Langlands.RealCoveringGroups.borelCompactIntersection_comap_eq_exponentialCentralizer
    - Langlands.RealCoveringGroups.originalConnectedFactor_compactCartan_eq_exponentialCentralizer
    - Langlands.RealCoveringGroups.exists_originalLinearLevi_product_with_borel_compact_preimages
---

# The Borel Factorization of the Real Imaginary-Parameter Levi

**Proposition.** Let $G$ be a smooth affine geometrically connected real algebraic group, and let $A$ be a
geometrically maximal split torus. Let $\theta$ be an algebraic
Cartan involution of $G$ with compact real form. Assume that the
differential image of $A$ is a split Cartan subalgebra $\mathfrak a$
and that $d\theta(H)=-H$ for the given $H\in\mathfrak a$.
Let $B$ be the original Borel subgroup of $G(\mathbb R)$ with
$B\cap\theta(B)=A(\mathbb R)$. Write $L=Z_G(\exp H)$ and
$B_L=B\cap L(\mathbb R)$, where the intersection uses the real
points of the centralizer inclusion. Then
$$L(\mathbb R)=B_L L(\mathbb R)^\circ.$$
For a covering homomorphism $p:\widetilde L\to L(\mathbb R)$
of Lie groups, one also has
$$\widetilde L=p^{-1}(B_L)\widetilde L^\circ.$$

**Proof.** The differential identity shows that
$\theta(\exp H)=(\exp H)^{-1}$. Thus $\theta$ restricts to $L$
with compact real form by the
[[node:unitary_shimura.parabolic_compact_differential|compact real-form comparison]].
The [[node:unitary_shimura.cocharacter_conjugation|split Cartan centralizer theorem]]
gives smoothness and geometric connectedness. The torus $A$ factors
through $L$ as a geometrically maximal split torus by the
[[node:unitary_shimura.algebraic_imaginary_centralizer|algebraic centralizer theorem]].
Equivariance of the centralizer
inclusion gives $B_L\cap\theta(B_L)=A(\mathbb R)$ inside $L(\mathbb R)$.
The [[node:unitary_shimura.linear_pseudospherical_criteria|compact Cartan component theorem]]
therefore gives an element of $A(\mathbb R)$ in every connected
component of $L(\mathbb R)$. For such an element $b$ in the
component of $g$, the element $b^{-1}g$ lies in $L(\mathbb R)^\circ$.
The inclusion $A(\mathbb R)\subset B_L$ proves the first assertion.
For the covering, a path from $p(x)$ to a point of $B_L$ in the same
component lifts to a path starting at $x$. Its endpoint lies in
$p^{-1}(B_L)$ and in the component of $x$, giving the second assertion.
$\square$

The same factorization holds on the image of $L(\mathbb R)$ inside
$G(\mathbb R)$, with the Borel inverse image inside that subgroup.
Indeed, the range restriction of the inclusion is a continuous
homomorphism onto the image. It carries the original Borel factor
into the Borel of the image and the identity component into the
identity component. This is the form used for the ambient
real-point subgroup and its covering preimage.

**Proposition.** Retain $G$, $A$, $B$, and $\theta$ as above, and
write $K=G(\mathbb R)^\theta$. Let $p:H\to G(\mathbb R)$ be a
smooth homomorphism of finite-dimensional real Lie groups with
finite kernel. If $W\subseteq\operatorname{Lie}(H)$ is a real
linear subspace whose differential image is $\mathfrak a$, then
$$p^{-1}(B)\cap p^{-1}(K)=Z_H(\langle\exp W\rangle)\cap p^{-1}(K).$$

**Proof.** Since $K$ consists of fixed points of $\theta$,
$B\cap K=(B\cap\theta(B))\cap K=A(\mathbb R)\cap K$. The
[[node:unitary_shimura.cocharacter_conjugation|split-torus centralizer theorem]]
identifies $p^{-1}(A(\mathbb R))$ with $Z_H(\langle\exp W\rangle)$.
Taking inverse images in the first identity gives the claim.
$\square$

For $H=G(\mathbb R)^\circ$ and $p$ the inclusion, take $W$ to
be the inverse image of $\mathfrak a$ under $dp$. The inclusion
has trivial kernel and its differential is an isomorphism because
$H$ is open. Thus the identity identifies the compact Cartan of
the restricted Borel with the compact centralizer of the
exponentials of its restricted split Cartan.
