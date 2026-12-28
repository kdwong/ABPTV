---
id: harish_chandra.graph_growth
title: Uniform growth in the graph seminorm
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_growth
- harish_chandra.graph_seminorm
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.GraphGrowth
  declarations:
  - Langlands.HarishChandra.Jacquet.shift_graph
  - Langlands.HarishChandra.Jacquet.graph_growth
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform growth in the graph seminorm

Let $`V`$ be a complex vector space and $`F:V\to\mathcal A`$ a linear map to a commutative complex algebra of finite type. Suppose $`FA=TF`$ for a first-order operator $`T`$ on $`\mathcal A`$. Let $`p`$ be submultiplicative with $`p(1)\le1`$.

**Theorem.** If $`(B_i)`$ is a finite family of operators on $`V`$ with $`B_i A=(A+\alpha_i)B_i`$, there exists $`r>0`$ such that

$$
 \lim_{n\to\infty} (r/n)^n P(A^nv)=0\qquad(v\in V),
 \qquad P(v)=p(Fv)+\sum_i p(F B_iv).
$$

**Proof.** The identity $`F B_i A^n=(T+\alpha_i)^n F B_i`$ follows by induction. The operators $`T+\alpha_i`$ are again of first order. Apply the uniform radius theorem to these operators and $`T`$, and sum the finitely many limits. $`\square`$
