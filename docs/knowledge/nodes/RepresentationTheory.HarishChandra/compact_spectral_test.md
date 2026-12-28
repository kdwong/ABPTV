---
id: harish_chandra.compact_spectral_test
title: Compact finite averages for the bounded Casimir spectrum
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_spectral_detection
- harish_chandra.coefficient_average
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactSpectralTest
  declarations:
  - Langlands.HarishChandra.Casimir.compact_spectral_test
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact finite averages for the bounded Casimir spectrum

**Proposition.** Suppose $`q:V\to E`$ has finite-dimensional codomain and its compact translates separate vectors. Assume that, for each $`\ell\in V^*`$, there is a compact finite functional $`f_\ell`$ whose restriction to every finite-dimensional compact submodule of scalar Casimir $`c\le b`$ is nonzero whenever $`\ell`$ has nonzero restriction. Then $`V_{\le b}`$ is finite dimensional.

**Proof.** Take a basis $`(e_j^*)`$ of $`E^*`$ and choose the functionals for $`\ell_j=e_j^*q`$. Enclose the finitely many $`f_{\ell_j}`$ in a single finite-dimensional compact submodule $`T`$ of $`V^*`$. Any scalar submodule in the stated range annihilated by $`T`$ is annihilated by all $`\ell_j`$, hence by $`q`$. Since the submodule is compact stable, separation by compact translates gives zero. Apply the preceding lemma. $`\square`$
