---
id: harish_chandra.rational_transition
title: Rationality of change of inducing chamber
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_parameters
- harish_chandra.regular_at_point
- harish_chandra.finite_multiplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.RationalTransition
  declarations:
  - Langlands.HarishChandra.HasOperatorValue.at_mem
  - Langlands.HarishChandra.HasOperatorValue.rational_transition
  - Langlands.HarishChandra.HasOperatorValue.regular_transition
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rationality of change of inducing chamber

Let $`A_z:V\to W`$ and $`C_z:V\to E`$ be compact morphisms
with operator values at $`x`$ on a set $`S`$ whose Zariski
closure contains $`x`$.
Assume rational compact actions and finite compact multiplicities.
Suppose that $`A_z`$ is bijective on this subset. Every scalar
coefficient of $`C_zA_z^{-1}`$ is rational there after clearing
a nonzero polynomial denominator. If $`A_x`$ denotes the
specialized operator and is bijective, then the transition
has regular value $`C_xA_x^{-1}`$.

**Proof.** For a fixed vector $`w\in W`$ the inverse images lie in
one finite-dimensional space $`U\subseteq V`$, since all inverse
maps commute with the compact action. On $`U`$ solve $`A_zv=w`$
and evaluate $`f(C_zv)`$. The finitely many
denominators required on $`U`$ have product nonzero at $`x`$,
hence nonzero at some point of $`S`$. At such a point all
coefficients of this system are regular. A nonzero minor
suffices for the solution. When $`A_x`$ is bijective include
$`x`$ and the prescribed values in the parameter set and
solve at $`x`$ itself. $`\square`$
