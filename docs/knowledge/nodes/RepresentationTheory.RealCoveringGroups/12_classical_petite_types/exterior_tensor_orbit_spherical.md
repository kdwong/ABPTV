---
id: unitary_shimura.exterior_tensor_orbit_spherical
title: The spherical multiplicity of the type A exterior tensor orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_compact_weyl
- unitary_shimura.exterior_tensor_orbit_weyl
- unitary_shimura.spherical_multiplicity_dual_invariants
- unitary_shimura.two_row_deletion_self_dual
- unitary_shimura.two_row_polytabloids
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl
  declarations:
  - Langlands.RealCoveringGroups.typeACompactExteriorTensorOrbitRepresentation
  - Langlands.RealCoveringGroups.typeACompactExteriorTensorOrbitFixedEquiv
  - Langlands.RealCoveringGroups.typeACompactExteriorTensorOrbitSphericalEquiv
  - Langlands.RealCoveringGroups.typeAExteriorTensorOrbitNormalizerSphericalEquiv
  - Langlands.RealCoveringGroups.typeACompactExteriorTensorOrbitSpherical_irreducible
  - Langlands.RealCoveringGroups.finite_typeACompactCartanIntersection
verification:
  alignment: pending
---

# The spherical multiplicity of the type A exterior tensor orbit

Let $`A`$ be the determinant-one diagonal Cartan in
$`G=\mathrm{SL}(n,\mathbb R)`$ and let $`K=\mathrm{SO}(n)`$.
Write $`M=K\cap A`$ and $`W=N_K(A)/M`$. Each element of $`M`$ is diagonal with entries $`\pm1`$ and determinant one, so $`M`$ is finite. For $`1\leq r`$ and $`2r\leq n`$,
choose disjoint coordinate pairs $`(a_j,b_j)`$ and scalars $`c_j`$
with $`c_j^2=-1`$. Let $`e_1,\ldots,e_n`$ be the coordinate basis of
$`\mathbb C^n`$. Let $`w`$ be the wedge of the vectors
$`e_{a_j}+c_j e_{b_j}`$, and let $`L`$ be the span of the $`K`$-orbit of
$`w\otimes w`$. For a function $`f`$ on the $`r`$-element subsets,
subset deletion is defined by $`(D_r f)(T)=\sum_{S\supset T} f(S)`$
for each $`(r-1)`$-element subset $`T`$.

**Proposition.** Under the isomorphism $`W\simeq S_n`$ given by the
permutation of coordinates, the spherical multiplicity
$`\mathrm{Hom}_M(L,\mathbb C)`$ is equivalent to the two-row
deletion representation $`\ker D_r`$. This spherical multiplicity is irreducible.

**Proof.** The inclusion of the orbit span in the ambient tensor
space identifies $`L^M`$ with the intersection of $`L`$ and the
ambient $`M`$-fixed subspace. The two actions of $`N_K(A)`$ on these
spaces agree under this identification, since both act on the
underlying tensor. Hence the identification is $`W`$-equivariant.
The diagonal projection gives a $`W`$-equivalence $`L^M\simeq\ker D_r`$.

The group $`M`$ is finite because its image in $`\mathrm{SO}(n)`$
is the group of determinant-one diagonal signs. Restriction to
$`L^M`$ identifies the spherical multiplicity with $`(L^M)^*`$ with
the contragredient action. Dualizing the diagonal equivalence and
using the invariant bilinear form on $`\ker D_r`$ gives the claimed
equivalence. The two-row deletion representation is irreducible
for $`2r\leq n`$. $`\square`$

The same equivalence holds when the orbit action is restricted directly
to the compact normalizer by its orthogonal matrix action. The
identification of the two multiplicity representations uses the
inclusion of the compact normalizer into the compact group.
