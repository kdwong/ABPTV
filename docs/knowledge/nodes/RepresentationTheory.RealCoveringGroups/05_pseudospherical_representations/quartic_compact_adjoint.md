---
id: unitary_shimura.quartic_compact_adjoint
title: Exponential conjugation under a quartic adjoint identity
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.long_root_compact_adjoint
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, p. 717
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialAdjointQuartic
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointQuartic
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
  declarations:
  - Langlands.RealCoveringGroups.exp_conj_eq_of_adjoint_quartic
  - Langlands.RealCoveringGroups.exp_conj_pi_div_two_eq_of_adjoint_quartic
  - Langlands.RealCoveringGroups.exp_conj_pi_eq_neg_of_adjoint_quartic
  - Langlands.RealCoveringGroups.lieAdjoint_lieGroupExp_quarter_and_half_of_quartic
  - Langlands.RealCoveringGroups.lieAdjoint_normalizedRotation_quarter_of_quartic
verification:
  alignment: pending
---

# Exponential conjugation under a quartic adjoint identity

**Lemma.** Let $`A`$ be a real Banach algebra with identity and let
$`Y,X\in A`$. Put $`T(U)=YU-UY`$ for $`U\in A`$. Suppose that
$`(T^2+1)(T^2+9)X=0`$, where $`1`$ denotes the identity operator. Define

$$
X_1=\frac{(T^2+9)X}{8},
\qquad
X_3=-\frac{(T^2+1)X}{8}.
$$

Then for every $`t\in\mathbb R`$,

$$
e^{tY}Xe^{-tY}
=\cos(t)X_1+\sin(t)TX_1
+\cos(3t)X_3+\frac{\sin(3t)}3TX_3.
$$

In particular,

$$
e^{(\pi/2)Y}Xe^{-(\pi/2)Y}=\frac{T^3X+7TX}{6},
\qquad
e^{\pi Y}Xe^{-\pi Y}=-X.
$$

**Proof.** The definitions give $`X=X_1+X_3`$, and the quartic identity
gives $`T^2X_1=-X_1`$ and $`T^2X_3=-9X_3`$. For $`j\in\lbrace1,3\rbrace`$ apply the
[[node:unitary_shimura.long_root_compact_adjoint|cubic adjoint formula]]
with $`Y/j`$ in place of $`Y`$, $`X_j`$ in place of $`X`$, and $`jt`$ in place of
$`t`$. Indeed, $`(T/j)^2X_j=-X_j`$ implies the cubic identity on $`X_j`$.
Adding the two formulas gives the claimed expression. Substitution of
$`t=\pi/2`$ gives $`TX_1-TX_3/3=(T^3X+7TX)/6`$. Substitution of $`t=\pi`$
gives $`-X_1-X_3=-X`$. $`\square`$

**Corollary.** Let $`G`$ be a real Lie group with a faithful smooth
homomorphism into the units of a real Banach algebra, and let
$`Z,X\in\mathrm{Lie}(G)`$. If $`T=\mathrm{ad}Z`$ satisfies
$`(T^2+1)(T^2+9)X=0`$, then

$$
\mathrm{Ad}(\exp(\pi Z/2))X=\frac{T^3X+7TX}{6},
\qquad
\mathrm{Ad}(\exp(\pi Z))X=-X.
$$

For the lifted normalized rotation $`\gamma_\alpha`$ on $`\widetilde K`$,
the quarter-rotation identity holds with $`Z=\gamma_\alpha'(0)`$ and
$`\mathrm{Ad}(\gamma_\alpha(\pi/2))`$ on any compact tangent vector
satisfying the same polynomial identity, under the normalized group
hypotheses of the maximal-length comparison.

**Proof.** The faithful homomorphism has injective differential.
That differential preserves Lie brackets and carries the adjoint
action of the exponential to conjugation by the algebra exponential.
The displayed identities therefore follow from the lemma. For the
lifted rotation, the projection has injective differential and sends
$`\gamma_\alpha(t)`$ to the exponential of the projected tangent
multiplied by $`t`$. Applying the first identity to the projected
tangent vector gives the result on $`\widetilde K`$. $`\square`$
