---
id: unitary_shimura.transported_root_rotations
title: Transport of normalized root rotations and equality of central endpoints
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_types
- unitary_shimura.root_rotation_fixed_subgroup
- unitary_shimura.connected_cover_center
- unitary_shimura.pseudospherical_class_count
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootConjugation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalClassAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport
  declarations:
  - Langlands.RealCoveringGroups.normalizedRootRotation_conj_eq_or_reverse_of_root_transport
  - Langlands.RealCoveringGroups.normalizedRootRotation_conj_eq_or_reverse_of_torus_image
  - Langlands.RealCoveringGroups.root_apply_normalized_diagonal
  - Langlands.RealCoveringGroups.normalizedQuarterRotation_lieAdjoint_cartan_of_faithful
  - Langlands.RealCoveringGroups.normalizedQuarterRotation_lieAdjoint_cartan_derived_of_faithful
  - Langlands.RealCoveringGroups.prescribedRootElements_reflectionPerm_of_involutive
verification:
  alignment: pending
---

# Transport of normalized root rotations and equality of central endpoints

**Proposition.** Let a real reductive Lie group $`G`$ with a double
cover $`p:\widetilde G\to G`$ have a normalized root family
$`(\phi_\alpha,\gamma_\alpha)`$ for a split Cartan subalgebra
$`\mathfrak a`$ negated by the Cartan involution. For
$`x\in\widetilde K`$, suppose that $`\mathrm{Ad}(p(x))`$
restricts to an automorphism $`w`$ of $`\mathfrak a`$.
If $`\alpha=\beta\circ w`$, then either
$`x\gamma_\alpha(t)x^{-1}=\gamma_\beta(t)`$ for every $`t\in\mathbb R`$
or $`x\gamma_\alpha(t)x^{-1}=\gamma_\beta(-t)`$ for every $`t\in\mathbb R`$.

**Proof.** Composing $`\phi_\alpha`$ with $`\mathrm{Ad}(p(x))`$
carries the upper generator into the root space for $`\beta`$.
Because $`p(x)`$ is fixed by the Cartan involution, the composite
intertwines negative transpose with that involution. The uniqueness
up to sign of the normalized compact generator for $`\beta`$ gives
$`\mathrm{Ad}(p(x))Z_\alpha=\pm Z_\beta`$.
Naturality of the exponential identifies the two projected
one-parameter subgroups after the corresponding choice of sign.
Uniqueness of lifts from $`\mathbb R`$ gives the stated equality
in $`\widetilde G`$. $`\square`$

**Corollary.** In the linear group, let $`A`$ be the image of an
abelian Lie group under a smooth homomorphism whose differential
has image the split Cartan subalgebra. For each $`m\in A\cap K`$ and
root $`\alpha`$, either $`m\gamma_\alpha(t)m^{-1}=\gamma_\alpha(t)`$
for all $`t\in\mathbb R`$ or
$`m\gamma_\alpha(t)m^{-1}=\gamma_\alpha(-t)`$ for all $`t\in\mathbb R`$.

**Proof.** The adjoint action of $`m`$ fixes the split Cartan
subalgebra pointwise by naturality of the differential and
commutativity in the domain. As $`m`$ is fixed by the Cartan
involution, conjugation by $`m`$ preserves the relations defining
the normalized compact generator for $`\alpha`$. Uniqueness up
to sign and the exponential formula for the normalized root
curve give the two alternatives. $`\square`$

**Proposition.** Assume that $`G`$ has a faithful smooth representation
in the units of a real Banach algebra and that $`\phi_\alpha`$ is the
differential of the given rank-one homomorphism. Put
$`H_\alpha=\phi_\alpha(\mathrm{diag}(1,-1))`$. Then
$`\alpha(H_\alpha)=2`$, and for every $`H\in\mathfrak a`$,

$$
\mathrm{Ad}\bigl(p(\gamma_\alpha(\pi/2))\bigr)H
= H-\alpha(H)H_\alpha .
$$

**Proof.** The relation between the diagonal and upper generators
in $`\mathfrak{sl}_2(\mathbb R)`$ implies $`\alpha(H_\alpha)=2`$,
since the image of the upper generator is nonzero. The projected
curve and the image of the matrix rotation have the same tangent
generator. Thus they coincide. The matrix quarter rotation
negates the diagonal generator. It fixes every element of
$`\ker(\alpha)`$ in the adjoint action, since those elements commute
with the infinitesimal generator of the rotation. This last
assertion follows by exponentiating in the faithful realization.
Decompose $`H`$ as an element of $`\ker(\alpha)`$ plus
$`\alpha(H)H_\alpha/2`$. $`\square`$

**Corollary.** If the prescribed endpoint of a root $`\beta`$ is
involutive, conjugation by the quarter rotation for $`\alpha`$ carries
it to the prescribed endpoint of $`s_\alpha\beta`$.

**Proof.** The preceding propositions identify conjugation of the
rotations up to parameter reversal. Thus the conjugated endpoint is
the endpoint of the reflected root or its inverse. It is involutive,
so these two values agree. $`\square`$

**Corollary.** In the setting of the
[[node:unitary_shimura.pseudospherical_class_count|pseudospherical class count]],
suppose one nonmetaplectic endpoint projects to a nonidentity element
of $`Z(G)`$, and compact normalizer elements transport its root to
each nonmetaplectic root. Then the subgroup generated by the lifted
nonmetaplectic endpoints omits $`z`$.

**Proof.** The chosen endpoint is central in $`\widetilde G`$.
The first proposition conjugates its rotation to each of the other
nonmetaplectic rotations up to parameter reversal. At $`\pi`$,
parameter reversal inverts an endpoint, and each of these endpoints
squares to $`1`$. Hence the endpoints are all equal. Their common
value has order two and projects to a nonidentity element, so
the subgroup it generates omits $`z`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/transported_root_rotations.md) includes supplementary proofs for this entry.
