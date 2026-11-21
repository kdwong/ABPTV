---
id: unitary_shimura.type_a_even_exterior_lowest_grassmann_type
title: The lowest exterior type in an even Grassmannian quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_even_exterior_grassmann_quotient
- unitary_shimura.type_a_grassmann_quotient_weight
- unitary_shimura.type_a_even_grassmann_matching_profiles
- unitary_shimura.type_a_compact_weight_norm
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenExteriorLowestGrassmannType
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenExteriorLowestGrassmannType
verification:
  alignment: pending
---

# The lowest exterior type in an even Grassmannian quotient

**Proposition.** Let $1\leq q\leq l$ and use the ordered paired coordinates on $\mathbb R^{2l}$. Let $A_j$ consist of the first $j$ negative endpoints of the paired planes. Let $Z(A_j)$ be the smooth compact-finite representation of $\operatorname O(2l)$ on the corresponding real Grassmannian. For every equivariant injection $e:Z(A_{q-1})\to Z(A_q)$, the prescribed exterior type occurs in $Z(A_q)/e(Z(A_{q-1}))$, with a connected summand of highest weight $c=(2^q,0,\ldots,0)$. Every irreducible type in the quotient has an irreducible connected summand with highest weight $m$ of [[node:unitary_shimura.type_a_compact_weight_norm|shifted norm]] at least that of $c$. Every equality case is equivalent to the prescribed exterior type as a representation of $\operatorname O(2l)$.

**Proof.** The even exterior occurrence theorem gives the
irreducible orthogonal exterior orbit and its connected summand.
Restricting the ambient differential to the connected orbit gives
the highest-weight equations of the exterior generator. Lift each
occurrence in the quotient to the upper Grassmannian using a section
of the quotient projection, which exists by compact semisimplicity.
The successive-quotient weight theorem then gives, for a competing
type, an irreducible connected summand with $N(m)\geq N(c)$, where
$N$ denotes the shifted norm. Equality implies $|m_i|=c_i$ for every
$i$. For $i<l$, dominance implies $m_i\geq |m_l|\geq 0$, so $m_i=c_i$.
The comparison of even orthogonal types with matching profiles
gives the required equivalence. $\square$
