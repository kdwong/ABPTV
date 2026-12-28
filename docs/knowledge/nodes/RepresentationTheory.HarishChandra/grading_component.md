---
id: harish_chandra.grading_component
title: The component in the positive split direction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.difference_bound
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.GradingComponent
  declarations:
  - Langlands.HarishChandra.Casimir.grading_component
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The component in the positive split direction

**Proposition.** Use the row estimates with $0\le t\le1$, $b\ge0$, and skew symmetric contractions $D_i$. Let $u$ have norm one and $\sum_i\|D_i u\|^2=1$. Suppose $\|F_i\|\le b$ and $\|F_i-D_i u\|\le tb$. Fix an index $h$ with row bound $L$. Suppose $A_{ihk}=0$ for $i\ne k$ and for each $i$ either $A_{ihi}\le-1$, or $A_{ihi}=0$ and $\|D_i u\|\le tb$. Then
$$
 1\le (n b^2+Lb)t+\|(BF)_h\|
$$
where $n$ is the number of indices.

**Proof.** The scalar product of $u$ with the principal term in row $h$ is $\sum_i(-A_{ihi})\|D_i u\|^2$. The omitted squares are each at most $t^2 b^2\le t b^2$. The error in the principal term is at most $Ltb$ by the row estimates. Apply the Cauchy–Schwarz inequality. $\square$
