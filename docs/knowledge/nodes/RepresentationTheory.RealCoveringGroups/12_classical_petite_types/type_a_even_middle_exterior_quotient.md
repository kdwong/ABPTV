---
id: unitary_shimura.type_a_even_middle_exterior_quotient
title: The middle exterior type in the even Grassmannian quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_exterior_weights
- unitary_shimura.type_a_even_paired_highest_weight_uniqueness
- unitary_shimura.type_a_orthogonal_exterior_irreducible
- unitary_shimura.type_a_exterior_grassmann_quotient_occurrence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenExteriorOrbitReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenMiddleExteriorQuotient
  declarations:
  - Langlands.RealCoveringGroups.typeAEvenExteriorOrbit_reflected_of_nonzero_last
  - Langlands.RealCoveringGroups.exists_typeAEvenMiddleExteriorGrassmannQuotient
verification:
  alignment: pending
---

# The middle exterior type in the even Grassmannian quotient

**Proposition.** Let $q\geq1$ and use paired coordinates $(a_i,b_i)$ for $1\leq i\leq q$ in a real coordinate space of dimension $2q$. Suppose that $x$ is a nonzero vector in an exterior tensor square. Suppose that its connected orbit span is irreducible and that $x$ satisfies the paired highest-weight equations with integral weight $m=(m_1,\ldots,m_q)$ and $m_q\ne0$. Put $g$ equal to reflection in $b_q$. The connected orbit spans of $x$ and $gx$ are irreducible and inequivalent. The full orthogonal orbit span of $x$ is irreducible.

**Proof.** Conjugation by $g$ transports the connected action on the orbit span of $x$ to that on the orbit span of $gx$. The matrix differential comparison gives the reflected highest weight $(m_1,\ldots,m_{q-1},-m_q)$. If the two connected representations were equivalent, transport the original highest-weight vector through an equivalence. The two resulting highest-weight vectors in one irreducible representation satisfy the paired equations for the same ordered rotations. Uniqueness implies $m_q=-m_q$, a contradiction. The full orthogonal span is the sum of these inequivalent connected orbit spans, and the reflection exchanges them. The irreducibility criterion for exchanged summands applies. $\square$

**Corollary.** Let $A_j$ consist of the first $j$ negative endpoints $a_i$, and let $Z(A_j)$ be the representation of $\operatorname{O}(2q)$ on the smooth compact-finite functions of the associated real Grassmannian. For every equivariant injection $e:Z(A_{q-1})\to Z(A_q)$, the quotient $Z(A_q)/e(Z(A_{q-1}))$ contains an irreducible orthogonal exterior representation with connected highest weights $(2^{q-1},2)$ and $(2^{q-1},-2)$, where $2^{q-1}$ denotes a sequence of $q-1$ entries equal to $2$.

**Proof.** Take the exterior tensor $x$ furnished by the supported highest-weight construction for $(2^{q-1},2)$. Its connected orbit span is irreducible. The preceding proposition gives the irreducible full orthogonal span, and the reflection formula gives the two stated weights. Each wedge factor supporting $x$ has one endpoint in $A_q$ and the other outside it. The block pairing is nonzero on $x$. Since $|A_{q-1}|=q-1$, the exterior vanishing theorem and quotient occurrence criterion give the required inclusion. $\square$
