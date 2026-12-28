---
id: harish_chandra.specialize_induction
title: Intertwining operators at arbitrary points of a spectral line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.line_specialization
- harish_chandra.rational_induction
- harish_chandra.line_action
- harish_chandra.word_generators
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.SpecializeInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.specialize_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Intertwining operators at arbitrary points of a spectral line

**Theorem.** Let $`P,Q`$ be parabolics with common Levi and an admissible inducing module. In their common compact realization $`V`$ let the normalized induction parameters vary along an affine complex line. Suppose that $`A(z)`$ intertwines the two actions on an infinite subset $`S`$ of the line, that the source is simple at some $`z_0\in S`$, and that $`c(z)=f(A(z)v)`$ does not vanish on $`S`$ for a fixed vector and functional. For every $`x\in\mathbb C`$ at which the source is finitely generated over $`U(\mathfrak g)`$, there are a polynomial $`P_0`$ nonzero at $`z_0`$ and an integer $`m\ge0`$ such that

$$
\left.\frac{P_0(z)A(z)}{(z-x)^m c(z)}\right|_{z=x}
$$

exists as a coefficientwise regular value on $`S\setminus\lbrace x\rbrace`$ and is a nonzero $`(\mathfrak g,K)`$-homomorphism at $`x`$.

**Proof.** Compact Frobenius reciprocity gives admissibility. Adjoin $`v`$ to a finite generating set at $`x`$. Apply [[node:harish_chandra.rational_induction|rationality of ratios]] at $`z_0`$ and use [[node:harish_chandra.line_action|finite spans on the line]] for the action of each word. The assertion follows from [[node:harish_chandra.line_specialization|nonzero specialization]]. $`\square`$

**Remark.** The theorem does not prescribe the scalar of an integral operator. It applies also to singular parameters and to pairs of parabolics which are not opposite.
