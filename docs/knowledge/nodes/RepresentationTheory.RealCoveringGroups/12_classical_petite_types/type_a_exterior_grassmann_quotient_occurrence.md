---
id: unitary_shimura.type_a_exterior_grassmann_quotient_occurrence
title: Occurrence of the exterior orbit in a Grassmannian quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_grassmann_successive_quotient
- unitary_shimura.type_a_orthogonal_block_exterior_pairing
- unitary_shimura.type_a_orthogonal_exterior_block_occurrence
- unitary_shimura.type_a_orthogonal_exterior_irreducible
- unitary_shimura.orthogonal_exterior_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorQuotientOccurrence
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPairedExteriorGrassmannQuotient
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAOrthogonalExteriorOrbit_in_grassmannQuotient_of_pairing_ne_zero
  - Langlands.RealCoveringGroups.exists_typeAOrthogonalExteriorOrbit_in_grassmannQuotient
  - Langlands.RealCoveringGroups.exists_typeAExteriorGrassmannQuotient_of_pairedPlanes_of_lt
  - Langlands.RealCoveringGroups.exists_typeAExteriorGrassmannQuotient_of_pairedPlanes_of_lt_with_matrix
verification:
  alignment: pending
---

# Occurrence of the exterior orbit in a Grassmannian quotient

**Proposition.** Let $A$ and $A'$ be coordinate blocks in a real coordinate space of dimension $n$, and let $e:Z(A)\to Z(A')$ embed their smooth compact-finite Grassmannian representations. Let $q\geq1$ and $2q\leq n$. Choose $q$ disjoint ordered coordinate pairs and form the tensor square of their exterior product with isotropic coefficients. If its block pairing at $A'$ is nonzero, its orthogonal orbit span is irreducible, and $|A|<q$, then the orbit span embeds in $Z(A')/e(Z(A))$. In particular, the block pairing is nonzero if every pair has its first coordinate in $A'$ and its second outside, or if every pair has its second coordinate in $A'$ and its first outside.

**Proof.** The block pairing gives an occurrence of the exterior orbit in $Z(A')$. Every intertwiner from it to the lower Grassmannian functions is zero by the block vanishing theorem. It is therefore absent from $Z(A)$ and survives the quotient by the range of $e$. Nonvanishing in either split orientation follows from the evaluation of the block pairing on the exterior generator. $\square$

**Proposition.** In paired Cayley coordinates, suppose that $q\geq1$ and $2q<n$. Let $A_j$ be the block consisting of the negative endpoints of the first $j$ ordered planes. For every equivariant injection $e:Z(A_{q-1})\to Z(A_q)$, the irreducible exterior orbit of the prescribed highest weight $(2^q,0,\ldots,0)$ embeds in $Z(A_q)/e(Z(A_{q-1}))$. Its restriction to the connected group is the irreducible orbit of the same highest-weight vector.

**Proof.** The exterior highest-weight construction supplies a tensor square of a wedge whose $q$ factors are supported on the first $q$ planes. Its connected orbit is irreducible. Since $2q<n$, the full orbit has the same span and is irreducible. Each negative endpoint lies in $A_q$ and each positive endpoint lies outside $A_q$. The block pairing is consequently nonzero on the generator. Since $|A_{q-1}|=q-1$, the preceding proposition supplies the required embedding. $\square$

The same construction retains the Cayley differential $C$ with
$C(z\otimes X)=2zX$ in skew-matrix coordinates. If $F$ is the chosen
change to isotropic coordinates, the paired differential is $F\circ C$.
