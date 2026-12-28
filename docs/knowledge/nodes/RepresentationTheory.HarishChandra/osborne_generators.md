---
id: harish_chandra.osborne_generators
title: A generating space invariant under all compact endomorphisms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_projection
- harish_chandra.lie_generation
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneGenerators
  declarations:
  - Langlands.HarishChandra.Osborne.stable_generators
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A generating space invariant under all compact endomorphisms

**Lemma.** Every Harish-Chandra module has a finite-dimensional generating space $`W`$ stable under $`\mathfrak k`$ and under every endomorphism commuting with $`K`$.

**Proof.** For each of finitely many generators choose a finite sum of full isotypic components containing it. The sum $`W`$ of these spaces is finite dimensional by admissibility and is preserved by all compact endomorphisms. Stability under $`\mathfrak k`$ follows by differentiating the identically zero functions $`k\mapsto f(\rho(k)v\bmod W)`$ for $`v\in W`$ and $`f\in(V/W)^*`$. $`\square`$
