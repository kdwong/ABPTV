---
id: harish_chandra.regular_vectors
title: Regular specializations in a finite-dimensional subspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors
  declarations:
  - Langlands.HarishChandra.finite_expansion
  - Langlands.HarishChandra.polynomial_pairing
  - Langlands.HarishChandra.regular_pairing
  - Langlands.HarishChandra.regular_vector
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular specializations in a finite-dimensional subspace

Use the algebra $`R`$, set $`S`$ and point $`x`$ of
[[node:harish_chandra.regular_values|regular values]]. Let $`V`$ be a
complex vector space and $`v_z`$ a family with values in a
finite-dimensional subspace of $`V`$.

**Lemma.** There exist $`e_1,\ldots,e_n`$ in $`V`$ and
$`\ell_1,\ldots,\ell_n`$ in $`V^*`$ such that
$`v_z=\sum_i\ell_i(v_z)e_i`$ for every $`z`$. The same expansion may
be required for any prescribed additional vector $`v`$.

**Proof.** Enlarge the subspace by the line through $`v`$, choose a
basis and extend its coordinate functionals to $`V`$. $`\square`$

**Proposition.** Suppose $`u_z\in V^*`$. If $`\ell(v_z)`$ and $`u_z(w)`$
belong to $`R`$ for every fixed $`\ell\in V^*`$ and $`w\in V`$, then
$`u_z(v_z)`$ belongs to $`R`$. If instead the two functions have regular
values $`\ell(v)`$ and $`u(w)`$ at $`x`$, then $`u_z(v_z)`$ has regular
value $`u(v)`$. Finally, whenever every $`\ell(v_z)`$ admits some regular
value, there exists $`v\in V`$ realizing such values simultaneously
for all $`\ell`$.

**Proof.** Apply the preceding lemma and form the finite sum
$`\sum_i\ell_i(v_z)u_z(e_i)`$. For the last assertion take
$`v=\sum_i c_i e_i`$, where $`c_i`$ is a regular value of $`\ell_i(v_z)`$.
Then $`\ell(v)`$ is a regular value for every $`\ell`$ by the finite
sum and product rules. $`\square`$
