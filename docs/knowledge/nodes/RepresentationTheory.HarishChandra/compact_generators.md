---
id: harish_chandra.compact_generators
title: Finite generation by compact submodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_actions
- harish_chandra.serre
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactGenerators
  declarations:
  - Langlands.HarishChandra.finite_generation_of_compact
  - Langlands.HarishChandra.finite_generation_of_components
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation by compact submodules

**Lemma.** Let $`V`$ be an algebraic $`(\mathfrak g,K)`$-module. If no proper joint submodule contains a prescribed finite-dimensional $`K`$-submodule $`U`$, then $`V`$ is finitely generated over $`U(\mathfrak g)`$. The same conclusion holds for a finite family of such subspaces when no proper joint submodule contains them all.

**Proof.** Compatibility of the two actions makes $`U(\mathfrak g)U`$ stable under the compact group. Thus it is the whole module. A basis of $`U`$ gives a finite generating set. For a finite family take the sum. $`\square`$
