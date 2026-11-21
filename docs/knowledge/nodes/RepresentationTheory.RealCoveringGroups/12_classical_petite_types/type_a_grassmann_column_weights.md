---
id: unitary_shimura.type_a_grassmann_column_weights
title: Column decomposition of even orthogonal highest weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_exterior_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGrassmannColumnWeights
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAGrassmannColumnSum
verification:
  alignment: pending
---

# Column decomposition of even orthogonal highest weights

For $0\le d\le r$, the column of length $d$ has value two at the
first $d$ coordinates and zero elsewhere. When $d=r$, its final
coordinate may instead have value minus two.

**Proposition.** Let $m\in(2\mathbb Z)^r$ satisfy
$m_i\ge |m_j|$ for $i<j$, and suppose that $m_i=0$ for $i>q$.
Then $m$ is a sum of columns of length at most $q$, with the negative
last coordinate used only if $m_r<0$.

**Proof.** Set $a_i=|m_i|/2$. The dominance inequalities imply that
$a_i$ is nonincreasing and that a negative $m_i$ can occur only in
the final coordinate. For each integer $t$ with $0\le t<\max_i a_i$,
let $d_t$ be the length of the initial interval where $a_i>t$.
Each $d_t$ is at most $q$. Take the column of length $d_t$ with its
final coordinate negative when $m_r<0$. Coordinate $i$ receives
$a_i$ contributions, each of magnitude two and with the sign of
$m_i$. Their sum is $m_i$. If $r=0$, take the empty sum. $\square$
