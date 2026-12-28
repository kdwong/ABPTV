---
id: harish_chandra.specialized_map
title: Linear maps and commutation at a regular specialization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_values
- harish_chandra.regular_vectors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.SpecializedMap
  declarations:
  - Langlands.HarishChandra.specialize_map
  - Langlands.HarishChandra.specialize_relation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Linear maps and commutation at a regular specialization

Use the algebra $`R`$ of scalar functions, the parameter set $`S`$, and
the point $`x`$ of the definition of a
[[node:harish_chandra.regular_values|regular value]]. Suppose every
element of $`R`$ vanishing on $`S`$ vanishes at $`x`$.

**Proposition.** Let $`A_z:V\to W`$ be linear. Suppose that for
each $`v`$ the vectors $`A_zv`$ belong to a fixed finite-dimensional
subspace, and that $`\ell(A_zv)`$ has a regular value at $`x`$ for
every $`v,\ell`$. Then there is a unique linear map $`B:V\to W`$
such that the value of each coefficient is $`\ell(Bv)`$.

Let $`P_z,Q_z`$ be endomorphisms of $`V,W`$ respectively, with all
fixed scalar coefficients in $`R`$. Suppose for each $`v`$ the vectors
$`P_zv`$ lie in a finite-dimensional subspace. If
$`A_zP_z=Q_zA_z`$ on $`S`$, then $`BP_x=Q_xB`$.

**Proof.** By [[node:harish_chandra.regular_vectors|finite-dimensional
specialization]] a vector $`Bv`$ realizes the values for each $`v`$.
Uniqueness of regular values and separation by linear forms imply
linearity and uniqueness of $`B`$. For the second assertion, apply
specialization of pairings to $`\ell A_z`$ and $`P_zv`$, then to
$`\ell Q_z`$ and $`A_zv`$. Their values agree by uniqueness. Since
$`\ell`$ is arbitrary this proves the equality. $`\square`$
