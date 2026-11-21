---
id: unitary_shimura.type_a_grassmann_quotient_weight
title: The shifted norm on successive Grassmannian quotients
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_grassmann_successive_quotient
- unitary_shimura.type_a_even_grassmann_first_occurrence
- unitary_shimura.type_a_odd_grassmann_first_occurrence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGrassmannQuotientWeight
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannHighestWeight_of_successiveQuotient
  - Langlands.RealCoveringGroups.exists_typeAOddGrassmannHighestWeight_of_successiveQuotient
verification:
  alignment: pending
---

# The shifted norm on successive Grassmannian quotients

**Proposition.** Let $V$ be an irreducible orthogonal type in the quotient of the smooth compact-finite Grassmannian representation of degree $q\geq1$ by the image of an equivariant inclusion from degree $q-1$. Take an irreducible special orthogonal summand of $V$. In the ordered rotation coordinates, its highest weight $m$ has even integral coordinates and support exactly the first $q$ coordinates. Let $c=(2^q,0,\ldots,0)$ and let $\rho_c$ be half the sum of the positive compact roots. Then
$$
\|c+2\rho_c\|^2\leq\|m+2\rho_c\|^2.
$$
Equality holds exactly when $m=c$ in odd dimension, and when $|m_i|=c_i$ for every $i$ in even dimension.

**Proof.** The successive quotient criterion gives an occurrence in degree $q$ and excludes every smooth compact-finite occurrence in degree $q-1$. The ambient occurrence supplies finite dimensionality and smoothness. Restriction along the special orthogonal inclusion preserves smoothness. The first-occurrence comparison in the appropriate parity now gives the support, the norm inequality, and the equality condition. $\square$
