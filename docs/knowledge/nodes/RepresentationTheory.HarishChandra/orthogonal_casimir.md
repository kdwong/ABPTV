---
id: harish_chandra.orthogonal_casimir
title: Compact equivariance of the negative sum of squares
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_form
- harish_chandra.casimir_difference
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.OrthogonalCasimir
  declarations:
  - Langlands.HarishChandra.Casimir.orthogonal_sum
  - Langlands.HarishChandra.Casimir.IsCompactForm.laplacian_map
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact equivariance of the negative sum of squares

**Lemma.** Let $`U`$ be complex orthogonal and $`Y_i`$ a family of endomorphisms of a complex vector space. Then

$$
 \sum_i\left(\sum_j U_{ij}Y_j\right)^2=\sum_jY_j^2 .
$$

**Proof.** Expand both factors and sum first over $`i`$. The coefficient of $`Y_jY_l`$ is $`\delta_{jl}`$. $`\square`$

**Proposition.** Under the compact form conditions, on every algebraic pair module the negative sum of squares of the actions of the $`Z_i`$ commutes with $`K`$.

**Proof.** By compatibility conjugation by $`k`$ replaces the generators by the orthogonal change of variables in the lemma. $`\square`$
