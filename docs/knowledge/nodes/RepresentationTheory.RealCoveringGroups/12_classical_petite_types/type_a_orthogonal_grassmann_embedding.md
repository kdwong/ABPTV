---
id: unitary_shimura.type_a_orthogonal_grassmann_embedding
title: Inclusions of real Grassmannian representations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_grassmann_compact_finite
- unitary_shimura.type_a_orthogonal_grassmann_occurrence_transfer
- unitary_shimura.type_a_orthogonal_grassmann_multiplicity
- unitary_shimura.multiplicity_free_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannEmbedding
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannCompactFiniteEmbedding
  - Langlands.RealCoveringGroups.exists_typeAOddGrassmannCompactFiniteEmbedding
verification:
  alignment: pending
---

# Inclusions of real Grassmannian representations

**Proposition.** Let $Z(q)$ denote the smooth compact-finite complex functions on the real Grassmannian of $q$-planes in $\mathbb R^n$, with its orthogonal action. If $0\leq q<p\leq\lfloor n/2\rfloor$, then there exists an injective $\mathrm O(n)$-equivariant map $Z(q)\to Z(p)$.

**Proof.** The representation $Z(q)$ is semisimple, with finite-dimensional smooth irreducible subrepresentations. If two irreducible subrepresentations are equivalent, compose their inclusions into the Grassmannian functions with an equivalence to obtain two maps from the same representation. By multiplicity one these maps are proportional, so their images coincide. Every irreducible subrepresentation of $Z(q)$ occurs in $Z(p)$ by occurrence transfer. The multiplicity-free embedding criterion gives the required map. $\square$

[Vogan, Corollary 7.5](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=22).
