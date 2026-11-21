---
id: unitary_shimura.type_a_even_reflected_connected_summand
title: The reflected connected summand of an even orthogonal type
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_even_paired_highest_weight_reflection
- unitary_shimura.complexified_finite_intertwiner_naturality
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.multiplicity_weyl_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannReflectedSummand
  declarations:
  - Langlands.RealCoveringGroups.typeAEvenPairedHighestWeight_reflected_summand
verification:
  alignment: pending
---

# The reflected connected summand of an even orthogonal type

**Proposition.** Let $j:W\to V$ be an injective special
orthogonal intertwiner between finite-dimensional smooth representations,
where $W$ is irreducible and the action on $V$ extends to the orthogonal
group. Use the paired coordinates in dimension $2(r+1)$ and let $g$
reflect the second axis of the final plane. Write $W^g$ for $W$ with
the action precomposed with conjugation by $g$. Then $W^g$ is smooth
and irreducible, and $j'(w)=\rho(g)j(w)$ is an injective special
orthogonal intertwiner. If $v\in W$ is a nonzero highest-weight
vector of weight $(m_0,\ldots,m_r)$, the same vector in $W^g$
is a highest-weight vector of weight $(m_0,\ldots,m_{r-1},-m_r)$.

**Proof.** Equivariance of $j'$ follows from $g^2=1$ and the
definition of the conjugated action. Conjugation is surjective,
so the invariant subspaces of $W^g$ are the invariant subspaces
of $W$. Smoothness follows by composing the orbit maps of $V$
with a linear left inverse to $j'$. Naturality transfers the original
highest-weight identities along $j$. Apply the reflection identity
to $j(v)$ and transfer the resulting relations through the injective
map $j'$ to $W^g$. $\square$
