---
id: harish_chandra.algebraic_specialization
title: Algebraic specialization of intertwining operators
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_values
- harish_chandra.regular_generators
- harish_chandra.specialized_map
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.AlgebraicSpecialization
  declarations:
  - Langlands.HarishChandra.algebraic_specialization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic specialization of intertwining operators

Let $`V`$ be an admissible rational $`K`$-module for a reductive algebraic
group and let $`\pi_z,\sigma_z`$ be actions of a monoid $`D`$ on $`V`$.
Suppose that all scalar coefficients are in an algebra $`R`$ of functions
on $`\Omega`$ and that $`\lbrace\pi_z(d)v:z\in\Omega\rbrace`$ spans a finite-dimensional
subspace for each $`v,d`$. Let $`S\subseteq\Omega`$ and suppose every
element of $`R`$ vanishing on $`S`$ vanishes at $`x`$.

**Theorem.** Let $`A_z\in\mathrm{End}_K(V)`$ intertwine the two
actions for $`z\in S`$. Suppose every coefficient of $`A_z`$ on a set of
generators of $`\pi_x`$ admits a regular value at $`x`$. Then there exists
a unique intertwiner $`B:\pi_x\to\sigma_x`$ with

$$
  \ell(Bv)=\left.\ell(A_zv)\right|_{z=x}
$$

in the sense of [[node:harish_chandra.regular_values|regular values]].
If one of the stipulated values is nonzero, $`B`$ is nonzero.

**Proof.** By [[node:harish_chandra.regular_generators|the generator theorem]]
every coefficient has a regular value. Each vector has its images in
a finite-dimensional subspace by admissibility. By
[[node:harish_chandra.specialized_map|specialization of linear maps]]
there is a unique linear map with these values. The specialization
of $`A_z\pi_z(d)=\sigma_z(d)A_z`$ is the intertwining relation for
every $`d`$. The last assertion follows by evaluating the specified
coefficient. $`\square`$
