---
id: unitary_shimura.type_a_odd_grassmann_first_occurrence
title: Lowest norm at first orthogonal Grassmannian occurrence in odd dimension
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_odd_grassmann_orthogonal_types
- unitary_shimura.type_a_grassmann_smaller_occurrence
- unitary_shimura.type_a_compact_weight_norm
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOddGrassmannFirstOccurrence
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAOddGrassmannHighestWeight_of_firstOccurrence
verification:
  alignment: pending
---

# Lowest norm at first orthogonal Grassmannian occurrence in odd dimension

Write $n=2r+1$ and order the rotation planes from $1$ to $r$.
For $0\le q\le r$ let $A_q$ be the coordinate subspace spanned by
the first coordinate of each of the first $q$ planes. Write
$B_q=\operatorname O(A_q)\times\operatorname O(A_q^\perp)$.
For $m=(m_1,\ldots,m_r)$ put
$N(m)=\sum_{i=1}^r(m_i+2(r-i)+1)^2$. Let $c_q$ have its
first $q$ coordinates equal to two and the others zero.

**Proposition.** Suppose an irreducible finite-dimensional
$\operatorname O(n)$-representation $V$ has smooth special orthogonal
restriction and occurs in the functions on
$B_q\backslash\operatorname O(n)$. If $q>0$, suppose it has no
nonzero intertwiner into the smooth compact-finite functions on
$B_{q-1}\backslash\operatorname O(n)$.
Then its special orthogonal highest weight $m$ has even nonnegative
coordinates, with precisely its first $q$ coordinates nonzero,
and $N(c_q)\le N(m)$. Equality holds if and only if $m=c_q$.

**Proof.** The special orthogonal restriction is irreducible.
Its highest weight is even and dominant and is zero after the
$q$th coordinate. If $m_i=0$ for some $i\le q$, then
$m_j=0$ for all $j>i$ by dominance. Its support is therefore contained
in the first $q-1$ rotation planes. The connected comparison gives
an embedding in the functions of the $(q-1)$st special orthogonal
Grassmannian. For any vector $v$, the
corresponding function is a matrix coefficient of the smooth
representation, with functional evaluation at the identity.
It is therefore smooth, and its translates span a finite-dimensional
space. Its unique orthogonal extension is also smooth and compact-finite
by the extension theorem for Grassmannian functions. The extended
embedding contradicts the assumption at $q-1$. Thus all the first
$q$ coordinates are nonzero. The shifted norm inequality and its
equality condition follow from the full-support norm comparison,
since the coordinates of $m$ are nonnegative. $\square$
