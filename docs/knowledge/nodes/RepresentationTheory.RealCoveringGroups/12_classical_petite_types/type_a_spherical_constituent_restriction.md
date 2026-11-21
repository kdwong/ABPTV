---
id: unitary_shimura.type_a_spherical_constituent_restriction
title: Restriction of the spherical constituent in real type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_triangular_orthogonal_factors
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.type_a_spherical_inducing_character
- unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalConstituentRestriction
  declarations:
  - Langlands.RealCoveringGroups.exists_equiv_typeASphericalConstituentRestriction
  - Langlands.RealCoveringGroups.isUnitarizable_typeASphericalConstituent_iff
verification:
  alignment: pending
---

# Restriction of the spherical constituent in real type A

**Proposition.** Take a normalized spherical principal series of
$\operatorname{GL}(n,\mathbb R)$ whose inducing parameter vanishes
on scalars, and the corresponding restricted principal series of
$\operatorname{SL}(n,\mathbb R)$. The special linear inducing space
has a distinguished spherical simple subquotient. For any spherical
simple subquotients on the two sides, the restriction of the general
linear subquotient to the special orthogonal group is isomorphic to
the special linear subquotient. The isomorphism intertwines the
complex Lie actions through the trace-zero projection from the
general linear Lie algebra to the special linear Lie algebra.

**Proof.** The [[node:unitary_shimura.type_a_triangular_orthogonal_factors|spherical fixed line]]
is fixed by the orthogonal group and has dimension one for the
special orthogonal action. The
[[node:unitary_shimura.type_a_spherical_inducing_character|restriction of inducing functions]]
identifies the two compact actions on restriction to the special
orthogonal group. The differentiated general linear action factors
through the trace-zero projection because the scalar action vanishes.
The determinant kernel is compact with its pulled-back Cayley atlas,
and the compact action on each inducing space is smooth and locally
finite for this kernel. The theorem on distinguished constituents
for finite-index compact restriction applies, since the compact
group determinant kernel is normal of finite index and the trace-zero
projection is surjective. $\square$

**Corollary.** For the same parameter, the general and special linear
spherical constituents are unitarizable simultaneously.

**Proof.** Both distinguished spherical constituents exist. The
proposition compares their original quotient actions through the
determinant kernel and the complexification of the real trace-zero
projection. The general comparison of invariant positive definite
forms under finite-index compact restriction and surjective real Lie
maps therefore applies. $\square$
