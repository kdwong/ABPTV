---
id: unitary_shimura.parabolic_compact_differential
title: Tensor Products, the Adjoint Action and Parabolic Intersections
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_coinduction_exactness
  - unitary_shimura.compact_representation_differential
  - unitary_shimura.compact_adjoint_variation
  - unitary_shimura.cartan_fixed_lie_structure
  - unitary_shimura.opposite_cocharacter_filtrations
  - unitary_shimura.cocharacter_conjugation
lean:
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ParabolicCompactAction
    - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexifiedGroupAdjoint
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.FiniteTensorProductDifferential
    - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexifiedGroupAdjointDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactTangentGeometry
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactIntersection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalParabolicFiltrationGeometry
  declarations:
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_tprod
    - Langlands.RealCoveringGroups.contMDiff_lieAdjoint_apply
    - Langlands.RealCoveringGroups.complexifiedGroupAdjoint
    - Langlands.RealCoveringGroups.complexifiedGroupAdjoint_map_lie
    - Langlands.RealCoveringGroups.complexifiedGroupAdjointLieEquiv
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_complexifiedGroupAdjoint
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_tprod_tmul
    - Langlands.RealCoveringGroups.finiteRepresentationDifferential_complexifiedGroupAdjoint
    - Langlands.RealCoveringGroups.exists_tangent_inf_of_eq_ambient
    - Langlands.RealCoveringGroups.range_homLieDifferential_inf_eq
    - Langlands.RealCoveringGroups.exists_involution_algebraicRealPointCentralizer
    - Langlands.RealCoveringGroups.exists_compactRealForm_algebraicRealPointCentralizer
    - Langlands.RealCoveringGroups.exists_lieGroup_parabolic_compact_intersection
    - Langlands.RealCoveringGroups.borel_le_imaginaryParameterFiltration_of_ranges
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Normalized parabolic induction in equations (8.2)(a) and (8.3)(a)
---

# Tensor Products, the Adjoint Action and Parabolic Intersections

**Lemma (tensor products and the adjoint action).** Let $`C`$ be a real Lie
group. If $`\rho`$ and $`\tau`$ are smooth finite-dimensional complex representations
of $`C`$, their tensor product is smooth and

$$
 d(\rho\otimes\tau)(Z)(v\otimes w)
 =d\rho(Z)v\otimes w+v\otimes d\tau(Z)w
$$

for all $`Z\in\mathrm{Lie}(C)`$ and all $`v,w`$ in their respective spaces.
Let $`j:C\to G`$ be a smooth homomorphism of finite-dimensional Lie groups.
Suppose $`G`$ admits a smooth homomorphism into the units of a real Banach
algebra with injective differential. For $`Y\in\mathrm{Lie}(G)_{\mathbb C}`$
one has

$$
 d(\mathrm{Ad}_{\mathbb C}\circ j)(Z)Y=[1\otimes dj(Z),Y].
$$

**Proof.** The matrix coefficients in a tensor basis are products of
the original coefficients. The product rule gives the first assertion.
The adjoint action is smooth by differentiation of conjugation. In the
ambient algebra the derivative of $`uXu^{-1}`$ at the identity in direction
$`A`$ is $`AX-XA`$. Apply this identity to the images of $`dj(Z)`$ and a
real tangent vector under the given differential. Injectivity and
complex linearity yield the second formula. $`\square`$

**Lemma (tangent intersections).** Let $`P,K`$ and $`C=P\cap K`$ be finite-dimensional real Lie
subgroups of a real Lie group $`G`$, with inherited topologies and smooth inclusions. Identify
their Lie algebras with their tangent images in $`\mathfrak g=\mathrm{Lie}(G)`$. Then
$`\mathfrak c=\mathfrak p\cap\mathfrak k`$. If $`B\subseteq P`$ is another such subgroup and
$`\mathfrak b+\mathfrak k=\mathfrak g`$, then $`\mathfrak p+\mathfrak k=\mathfrak g`$.

**Proof.** The inclusions into $`P,K`$ are continuous homomorphisms of Lie groups, hence smooth.
If $`X`$ belongs to both tangent images, $`\exp_G(tX)`$ lies in $`P`$ and $`K`$ by functoriality of
the exponential. This continuous homomorphism into $`C`$ is smooth and has derivative $`X`$.
The same exponential identity gives injectivity of the tangent inclusions. Finally
$`\mathfrak b\subseteq\mathfrak p`$ gives the [sum assertion](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ParabolicCompactTangentGeometry.lean#L153). $`\square`$

**Proposition (compact intersection).** Let $`G`$ be a smooth affine
algebraic group over $`\mathbb R`$. Let $`\theta`$ be an algebraic involution
of $`G`$ such that $`\theta(s)=s^{-1}`$ for $`s\in G(\mathbb R)`$. Write
$`L=Z_G(s)`$ and $`K=G(\mathbb R)^\theta`$. Assume $`L`$ is smooth and
$`P\subseteq G(\mathbb R)`$ is a subgroup such that
$`P\cap\theta(P)=L(\mathbb R)`$. Then $`P\cap K=L(\mathbb R)^\theta`$
is an embedded Lie subgroup. If $`G(\mathbb C)^{\theta\gamma}`$ is compact,
where $`\gamma`$ denotes complex conjugation, then $`L(\mathbb C)^{\theta\gamma}`$
and $`P\cap K`$ are compact.

**Proof.** An element centralizes $`s`$ precisely when it centralizes
$`s^{-1}`$, over every base algebra. Hence $`\theta`$ restricts to $`L`$.
A fixed point in $`P`$ belongs to $`\theta(P)`$, giving the equality. The
fixed subgroup of $`L`$ is smooth in characteristic zero, and its closed
immersion into $`G`$ induces the asserted
[[node:unitary_shimura.cartan_fixed_lie_structure|embedding on real points]].
The two asserted compact subgroups are closed in the given compact group.
$`\square`$

**Proposition (dominant imaginary parameter).** Let $`B`$ and $`P`$ be smooth
affine algebraic subgroups of a smooth affine real algebraic group $`G`$
with split semisimple Lie algebra. Suppose $`B`$ is geometrically connected
and $`P`$ is closed. Fix a split Cartan subalgebra $`\mathfrak a`$ and a
positive system. Let $`\eta`$ be a real linear functional on $`\mathfrak a`$
nonnegative on the simple coroots. Suppose the tangent image of $`B`$ is
$`\mathfrak a`$ together with a sum of positive root spaces, and the tangent image
of $`P`$ is $`\mathfrak a`$ together with the root spaces for
$`\eta(\alpha^\vee)\geq 0`$. Then $`B\subseteq P`$.

**Proof.** Each positive coroot is a nonnegative integral combination of
simple coroots. Hence $`\mathrm{Lie}(B)\subseteq\mathrm{Lie}(P)`$.
In characteristic zero the intersection $`B\cap P`$ is smooth, with Lie
algebra $`\mathrm{Lie}(B)`$. It therefore has the dimension of $`B`$
and equals $`B`$ by geometric connectedness. $`\square`$
