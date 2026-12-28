---
id: harish_chandra.simple_at_infinity
title: Generic simplicity from an action at infinity
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_operators
- harish_chandra.generic_invariant
- harish_chandra.countable_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.SimpleAtInfinity
  declarations:
  - Langlands.HarishChandra.operatorsAtInfinity.generic_simple
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic simplicity from an action at infinity

Let $`\pi_z`$ be representations of a monoid on a countably spanned
space $`V`$. Each action includes the same rational admissible
representation of $`K`$. Let $`\mathcal D_\infty(\pi)`$ be the
algebra of operators at infinity.

**Corollary.** If evaluation at $`0`$ of the multiplicative monoid
of $`\mathcal D_\infty(\pi)`$ acts irreducibly, then $`\pi_z`$ is
irreducible except on a countable set.

**Proof.** Every constant compact operator lies in
$`\mathcal D_\infty(\pi)`$. Its multiplicative monoid acts by
a polynomial family. Every $`\pi_{1/t}`$-submodule for $`t\ne0`$ is
invariant under this action at $`t`$. Apply the generic irreducibility
criterion and use the bijection $`t\mapsto t^{-1}`$ of the complex
line with zero fixed. $`\square`$
