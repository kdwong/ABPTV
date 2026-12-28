---
id: harish_chandra.coinvariant_separation
title: Finite-dimensional evaluation of normalized algebraic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.normalizer_separation
- harish_chandra.compact_values
- harish_chandra.normalized_induction
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CoinvariantSeparation
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.coinvariant_separation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite-dimensional evaluation of normalized algebraic induction

**Theorem.** Let $`I_P(E,\nu)`$ be the algebraic normalized induction of an irreducible admissible Levi module. Let $`\mathfrak u_M`$ be the image of the Levi minimal nilradical in an integral infinitesimal Iwasawa decomposition, and let the split part normalize $`\mathfrak u_M`$. Define $`q(v)`$ to be the class of $`v(1)`$ in $`E/\mathfrak u_M E`$. Then the target is finite dimensional, the compact translates of $`q`$ separate points, and $`\ker q`$ is stable under every $`Y\in\mathfrak p`$ whose Levi projection normalizes $`\mathfrak u_M`$.

**Proof.** The first coinvariant separation theorem for $`E`$ gives finite dimension. If $`q(kv)=0`$ for all $`k`$, apply this equality also at $`hk`$ for every element $`h`$ of the compact Levi subgroup. Equivariance of evaluation and separation for $`E`$ imply $`(kv)(1)=0`$ at all $`k`$. Separation for normalized induction gives $`v=0`$. A Lie element as in the assertion acts under evaluation by its Levi projection plus a scalar. Both summands preserve $`\mathfrak u_M E`$. $`\square`$
