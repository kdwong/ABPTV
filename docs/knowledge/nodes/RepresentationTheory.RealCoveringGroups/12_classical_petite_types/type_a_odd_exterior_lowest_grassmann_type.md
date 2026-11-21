---
id: unitary_shimura.type_a_odd_exterior_lowest_grassmann_type
title: The lowest exterior type in an odd Grassmannian quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_exterior_grassmann_quotient_occurrence
- unitary_shimura.type_a_grassmann_quotient_weight
- unitary_shimura.type_a_odd_grassmann_matching_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOddExteriorLowestGrassmannType
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAOddExteriorLowestGrassmannType
verification:
  alignment: pending
---

# The lowest exterior type in an odd Grassmannian quotient

**Proposition.** Let $1\leq q\leq r$ and use the ordered paired coordinates on $\mathbb R^{2r+1}$. Let $A_j$ be the coordinate block consisting of the negative endpoints of the first $j$ planes. Let $Z(A_j)$ be the smooth compact-finite representation of $\operatorname{O}(2r+1)$ on the corresponding real Grassmannian. For every equivariant injection $e:Z(A_{q-1})\to Z(A_q)$, the prescribed irreducible exterior representation occurs in $Z(A_q)/e(Z(A_{q-1}))$. Its connected highest weight is $c=(2^q,0,\ldots,0)$. Every irreducible type in the quotient has a paired highest weight $m$ with shifted norm at least that of $c$. If its shifted norm equals that of $c$, the type is equivalent to the exterior representation.

**Proof.** Since $2q<2r+1$, the paired exterior occurrence theorem gives the exterior representation in the quotient. Its generator has highest weight $c$ in the ambient exterior tensor square. The differentiated inclusion transfers the highest-weight equations to the orbit representation. The successive quotient norm theorem supplies the inequality and gives $m=c$ in the equality case. Both types occur in the upper Grassmannian, so the odd highest-weight comparison yields the asserted equivalence. $\square$
