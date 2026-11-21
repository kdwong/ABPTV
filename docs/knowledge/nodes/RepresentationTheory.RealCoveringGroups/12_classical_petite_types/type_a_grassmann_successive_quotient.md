---
id: unitary_shimura.type_a_grassmann_successive_quotient
title: Constituents of the successive real Grassmannian quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_grassmann_compact_finite
- unitary_shimura.type_a_orthogonal_grassmann_multiplicity
- unitary_shimura.type_a_orthogonal_grassmann_embedding
- unitary_shimura.multiplicity_free_quotient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannQuotient
  declarations:
  - Langlands.RealCoveringGroups.typeAOrthogonalGrassmannQuotient
  - Langlands.RealCoveringGroups.exists_injective_typeAOrthogonalGrassmannCompactFinite_iff
  - Langlands.RealCoveringGroups.exists_injective_typeAEvenGrassmannSuccessiveQuotient_iff
  - Langlands.RealCoveringGroups.exists_injective_typeAOddGrassmannSuccessiveQuotient_iff
verification:
  alignment: pending
---

# Constituents of the successive real Grassmannian quotient

**Proposition.** Let $Z(q)$ be the smooth compact-finite orthogonal representation on real Grassmannian functions of degree $q$. Let $1\leq q\leq\lfloor n/2\rfloor$ in dimension $n$, and let $e:Z(q-1)\to Z(q)$ be an equivariant inclusion. An irreducible representation $U$ occurs in $Z(q)/e(Z(q-1))$ if and only if $U$ occurs in $Z(q)$ and is absent from $Z(q-1)$. Occurrence in $Z(q)$ is equivalent to the existence of a nonzero intertwiner into the full quotient functions with smooth compact-finite image.

**Proof.** The target $Z(q)$ is semisimple. Any irreducible representation embedding in $Z(q)$ is finite-dimensional with smooth orbit maps. Restriction to the special orthogonal group is therefore smooth, so the orthogonal Grassmannian multiplicity-one theorem gives proportionality of intertwiners into $Z(q)$. The semisimple quotient comparison applies. The characterization of the smooth compact-finite subspace by membership gives the last equivalence by inclusion and restriction of codomain. A nonzero map from an irreducible representation is injective. $\square$

[Vogan, Corollary 7.5 and Definition 7.6](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=22).
