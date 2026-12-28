---
id: harish_chandra.orbital_differential
title: Differentiation on a translation invariant algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_differential
- harish_chandra.regular_functions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.OrbitalDifferential
  declarations:
  - Langlands.HarishChandra.Orbit.scalar_regular
  - Langlands.HarishChandra.Orbit.translation_differential
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Differentiation on a translation invariant algebra

**Lemma.** Let $`A`$ be a subalgebra of regular functions on the
complex affine group $`K`$, invariant under right translation.
Right translation differentiates to derivations $`D_Z`$ of $`A`$,
linear in $`Z\in\mathrm{Lie}K`$. Each ideal of $`A`$ stable
under right translation is stable under every $`D_Z`$.

**Proof.** The action on $`A`$ is rational because the functions
are regular and their right translates belong to $`A`$. Evaluation
at $`k`$ of $`D_Zf`$ is the tangent at one of $`h\mapsto f(kh)`$ in
the direction $`Z`$. The product rule gives the derivation formula.
If $`f`$ belongs to a stable ideal and a linear form vanishes on the
ideal, then that form vanishes on every translate of $`f`$. It
therefore vanishes on $`D_Z f`$ by differentiation. Linear forms
separate the quotient, proving stability. $`\square`$
