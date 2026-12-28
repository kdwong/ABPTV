---
id: harish_chandra.normalize_extension
title: Extending a relative form with a prescribed normalization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.artin_rees
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeExtension
  declarations:
  - Langlands.HarishChandra.Jacquet.extend_normalized
  - Langlands.HarishChandra.Jacquet.relative_order
  - Langlands.HarishChandra.Jacquet.finite_complement
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Extending a relative form with a prescribed normalization

**Lemma.** Let $`U,L,S\subseteq V`$ be complex subspaces with
$`S\cap(U+L)=0`$. If a form $`f`$ vanishes on $`U\cap L`$, there
is a form $`g`$ agreeing with $`f`$ on $`U`$ and zero on $`L+S`$.
Every subspace of finite codimension admits a finite-dimensional
complement.

**Proof.** One has $`U\cap(L+S)=U\cap L`$ by the disjointness
assumption. Apply the annihilator identity
$`(U\cap(L+S))^\perp=U^\perp+(L+S)^\perp`$ and take the
second summand. The last assertion follows since the quotient
map embeds any complement in the quotient. $`\square`$

**Proposition.** Suppose $`V`$ is finitely generated over
$`U(\mathfrak u)`$ for a finite-dimensional nilpotent Lie algebra
and $`U`$ is invariant. There is an $`n\geq0`$ such that every
form zero on $`\mathfrak uU`$ vanishes on
$`U\cap\mathfrak u^{n+1}V`$.

**Proof.** Apply Artin–Rees to the filtration with zeroth term
$`U`$ and all positive terms $`U\cap\ker f`$. The hypotheses give
the required stability. Alternatively apply the same argument
with every positive term equal to $`\mathfrak u U`$. This latter
choice gives $`n`$ independent of $`f`$. $`\square`$
