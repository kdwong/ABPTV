---
id: harish_chandra.compare_limit
title: Continuous specialization on a regular intertwining line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_along
- harish_chandra.regular_minors
- harish_chandra.regular_limit
- harish_chandra.weak_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.CompareLimit
  declarations:
  - Langlands.HarishChandra.IsRegularAlong.compare_limit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Continuous specialization on a regular intertwining line

**Theorem.** Suppose the two families of pair modules are generically irreducible along $`u`$ and the source compact representation is rational and admissible for a reductive group. Let $`T`$ be a nonzero regular specialization at $`x`$ along $`u`$. Suppose $`B(t)`$ are compact intertwiners which intertwine the infinitesimal actions at $`x+tu`$ for all $`t`$ near $`0`$. Suppose the coefficients of $`B(t)`$ converge at $`0`$ to those of a morphism $`U`$ at $`x`$. Then there exists a unique $`c\in\mathbb C`$ with $`U=cT`$.

**Proof.** Apply the weak value proposition with all linear functionals as tests and the whole complex parameter line as approach set. On the intersection of the generic sets of simplicity and regularity choose a representative $`A`$ of $`T`$. All two-by-two minors of the pair of operators $`B(t),A(x+tu)`$ vanish near zero on this set by Schur's lemma. Their coefficients have limits by hypothesis and the lemma on limits of regular coefficients. The intersection accumulates at zero, so the same minors vanish for $`U,T`$. A nonzero coefficient of $`T`$ determines $`c`$, and the minor equations give equality of all coefficients. $`\square`$
