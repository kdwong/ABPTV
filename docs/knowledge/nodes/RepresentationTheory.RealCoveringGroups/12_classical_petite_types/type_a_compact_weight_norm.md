---
id: unitary_shimura.type_a_compact_weight_norm
title: The shifted norm of orthogonal Grassmannian weights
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
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactWeightNorm
  declarations:
  - Langlands.RealCoveringGroups.typeACompactPositiveRootSum
  - Langlands.RealCoveringGroups.typeACompactPositiveRootSum_apply
  - Langlands.RealCoveringGroups.typeACompactWeightNorm
  - Langlands.RealCoveringGroups.typeACompactWeightNorm_exterior_le
verification:
  alignment: pending
---

# The shifted norm of orthogonal Grassmannian weights

Let $n=2r+\epsilon$, where $\epsilon\in\{0,1\}$. In rotation
coordinates the positive roots are $e_i-e_j$ and $e_i+e_j$ for
$i<j$, together with $e_i$ when $\epsilon=1$. Write $s$ for their sum
and define the shifted norm by $N(m)=\sum_i(m_i+s_i)^2$.

**Proposition.** For $1\le i\le r$, one has $s_i=2(r-i)+\epsilon$.
Fix $0\le q\le r$ and let $c_q$ have its first $q$ entries equal to
two and its other entries zero. Let $m$ be an even dominant weight
with support exactly in the first $q$ entries, where dominance means
$m_i\ge |m_j|$ for $i<j$ and $m_r\ge0$ in odd dimension.
Then $N(c_q)\le N(m)$, with equality if and only if
$|m_i|=(c_q)_i$ for every $i$.

**Proof.** Each pair of long positive roots contributes $2e_i$,
and there are $r-i$ possible later indices $j$. The short positive
root in odd dimension contributes one in each coordinate.
Dominance permits negative entries only in the last position in
even dimension, where the shift is zero. Hence $N(m)=N(|m|)$.
Evenness and the support assumption give $|m_i|\ge(c_q)_i$ for
every $i$. The shifted squares are strictly increasing on the
nonnegative half-line, which gives the inequality and the equality
criterion. $\square$

[Vogan, Definitions 4.8 and 7.6 and §5](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf)
