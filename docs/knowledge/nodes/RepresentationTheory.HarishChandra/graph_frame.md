---
id: harish_chandra.graph_frame
title: Controlling a compact frame by graph derivatives
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_weight
- harish_chandra.graph_seminorm
- harish_chandra.compact_oscillation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.GraphFrame
  declarations:
  - Langlands.HarishChandra.Jacquet.frame_identity
  - Langlands.HarishChandra.Jacquet.frame_bound
  - Langlands.HarishChandra.Jacquet.graph_oscillation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Controlling a compact frame by graph derivatives

Suppose $`r:\mathcal A\to C(L,\mathbb C)`$, $`e\in L`$ and the derivations $`D_j`$ satisfy the compact direction hypotheses. Suppose

$$
 F_{B_iv}=b_iF_v+\sum_j c_{ij}D_jF_v,
 \qquad r(\det c)(e)\ne0
$$

for a square matrix $`c`$ of regular coefficients. Put $`P(v)=\Vert r(F_v)\Vert_\infty+\sum_i\Vert r(F_{B_iv})\Vert_\infty`$.

**Theorem.** For every $`\delta>0`$ there is a neighborhood of $`e`$ on which

$$
 |r(F_v)(e)-r(F_v)(k)|\le\delta P(v)
$$

for all $`v`$.

**Proof.** Multiply the displayed identities by the adjugate matrix. This expresses $`(\det c)D_j F_v`$ as the sum over $`i`$ of $`\mathrm{adj}(c)_{ji}(F_{B_iv}-b_i F_v)`$. As the coefficients are bounded and $`|\det c|`$ is bounded away from zero on a neighborhood of $`e`$, all derivatives are bounded there by $`C P(v)`$ for a single $`C>0`$. Apply the preceding oscillation lemma with $`\delta/C`$. $`\square`$
