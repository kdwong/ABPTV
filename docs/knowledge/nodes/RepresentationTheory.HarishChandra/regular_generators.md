---
id: harish_chandra.regular_generators
title: Regularity on generators implies regularity on the induced module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_system
- harish_chandra.regular_vectors
- harish_chandra.finite_projection
- harish_chandra.finite_multiplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularGenerators
  declarations:
  - Langlands.HarishChandra.regular_generators
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regularity on generators implies regularity on the induced module

Let $`V`$ be an admissible rational module for a reductive algebraic
group $`K`$. Let $`\pi_z,\sigma_z`$ be two families of actions of a
monoid $`D`$ on $`V`$ with all scalar coefficients in an algebra $`R`$
of functions of $`z`$. Suppose $`A_z\in\mathrm{End}_K(V)`$
intertwines the two actions for $`z`$ in a set $`S`$. Fix a point $`x`$
and vectors $`u_i`$ for which the span of all $`\pi_x(d)u_i`$ is $`V`$.

**Theorem.** If $`\ell(A_z u_i)`$ has a regular value at $`x`$ for every
$`i`$ and $`\ell\in V^*`$, then so does $`\ell(A_zv)`$ for every $`v\in V`$.
The index set of generators may be infinite.

**Proof.** For each $`i`$ the vectors $`A_z u_i`$ are in a fixed
finite-dimensional subspace by admissibility. Thus they have a
simultaneous regular value by
[[node:harish_chandra.regular_vectors|specialization on a finite span]].
Choose a [[node:harish_chandra.finite_projection|central compact projection]]
$`p`$ with finite-dimensional range $`U`$ containing $`v`$. Write $`j:U\to V`$
for the inclusion and regard $`p`$ as a map to $`U`$.
The unknown $`a_z=\ell A_z j`$ belongs to $`U^*`$ and satisfies

$$
 a_z(p\pi_z(d)u_i)=\ell(jp\sigma_z(d) A_z u_i)
$$

by centrality of $`jp`$ and the intertwining property. The right sides
have regular values by specialization of pairings. At $`x`$ the vectors
$`p\pi_x(d)u_i`$ span $`U`$. Apply
[[node:harish_chandra.regular_system|the separating system lemma]]
to the coordinate of $`a_z`$ given by evaluation at $`v`$. $`\square`$
