---
id: harish_chandra.eigenform_depth
title: Uniform depth of ordinary eigenforms on submodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.uniform_intersection
- harish_chandra.artin_rees
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.EigenformDepth
  declarations:
  - Langlands.HarishChandra.Jacquet.eigenform_depth
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform depth of ordinary eigenforms on submodules

**Proposition.** Suppose $`V`$ is finitely generated over the
enveloping algebra of a finite-dimensional nilpotent Lie algebra
$`\mathfrak u`$. Let $`A`$ be a grading operator whose weights on
the chosen generators of $`\mathfrak u`$ lie in a finite subset
of $`[\epsilon,\infty)`$ with $`\epsilon>0`$. Let $`p(A)V\subseteq \mathfrak uV`$ with $`\mathrm{Re}z\ge b`$ for every root $`z`$
of $`p`$. Let $`U\subseteq V`$ be stable under $`A,\mathfrak u`$.
Suppose $`f`$ vanishes on $`\mathfrak uU`$ and $`fA=\eta f`$ on $`U`$.
If $`\mathrm{Re}\eta<b+d\epsilon`$ then $`f`$ vanishes on
$`U\cap\mathfrak u^d V`$.

**Proof.** Apply the Artin–Rees lemma to $`W_0=U`$ and
$`W_j=U\cap\ker f`$ for $`j>0`$. The operator $`A`$ preserves
both subspaces and $`(A-\eta)U\subseteq W_1`$. The uniform
intersection lemma with $`q=X-\eta`$ applies. $`\square`$
