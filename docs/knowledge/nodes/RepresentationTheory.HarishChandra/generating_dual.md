---
id: harish_chandra.generating_dual
title: A criterion for generation by a finite-dimensional compact submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_separating_space
- harish_chandra.compact_enlargement
- harish_chandra.dual_separation
- harish_chandra.compact_generators
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.GeneratingDual
  declarations:
  - Langlands.HarishChandra.Casimir.generated_of_dual
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A criterion for generation by a finite-dimensional compact submodule

**Theorem.** Let $`V`$ be an algebraic pair module and $`D`$ a pair module isomorphic to $`V^\vee`$. If there is a finite-dimensional subspace $`S\subseteq D`$ meeting every nonzero pair submodule of $`D`$ nontrivially, then $`V`$ is finitely generated over the enveloping algebra.

**Proof.** Regard $`S`$ as a space of linear forms on $`V`$. Take a finite-dimensional separating subspace as in the preceding lemma and enlarge it to a finite compact submodule $`L`$. Every proper pair submodule containing $`L`$ has a nonzero annihilator in $`D`$ by restricted dual separation. This annihilator is a pair submodule, so it meets $`S`$ nontrivially. Such an intersection is impossible by the choice of $`L`$. Thus $`L`$ generates as a pair module and hence over the enveloping algebra. $`\square`$
