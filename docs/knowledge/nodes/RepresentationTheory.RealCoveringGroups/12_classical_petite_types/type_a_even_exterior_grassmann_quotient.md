---
id: unitary_shimura.type_a_even_exterior_grassmann_quotient
title: Exterior occurrences in the even successive Grassmannian quotients
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_exterior_grassmann_quotient_occurrence
- unitary_shimura.type_a_even_middle_exterior_quotient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenExteriorGrassmannQuotient
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenExteriorGrassmannQuotient
  - Langlands.RealCoveringGroups.exists_typeAEvenExteriorGrassmannQuotient_with_matrix
verification:
  alignment: pending
---

# Exterior occurrences in the even successive Grassmannian quotients

**Proposition.** Let $1\leq q\leq l$ and use the ordered paired coordinates on $\mathbb R^{2l}$. Let $A_j$ consist of the first $j$ negative endpoints of the paired planes, and let $Z(A_j)$ be the smooth compact-finite representation on the corresponding real Grassmannian. For every equivariant injection $e:Z(A_{q-1})\to Z(A_q)$, the quotient $Z(A_q)/e(Z(A_{q-1}))$ contains an irreducible orthogonal exterior representation with a connected summand of highest weight $(2^q,0,\ldots,0)$.

**Proof.** If $q<l$, the paired exterior occurrence theorem applies to these coordinates and the connected orbit span is the irreducible restriction of the full orbit. If $q=l$, use the middle-degree exterior occurrence and take the connected summand with positive final coordinate. In both cases the paired differential retains its factorization $F\circ C$. Here $C(z\otimes X)=2zX$ in Cayley coordinates and $F(X)=S^{-1}XS$, where $S$ is the standard change to the ordered isotropic basis of the paired planes. $\square$
