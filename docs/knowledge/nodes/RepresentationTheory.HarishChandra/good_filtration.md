---
id: harish_chandra.good_filtration
title: Finite generation of the associated graded module
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_stabilization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.GoodFiltration
  declarations:
  - Langlands.HarishChandra.Osborne.HasGoodFiltration
  - Langlands.HarishChandra.Osborne.HasGoodFiltration.finite
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation of the associated graded module

**Definition.** For a Lie homomorphism $`i:\mathfrak u\to\mathfrak g`$
and a representation $`\sigma`$ of $`\mathfrak g`$ on $`V`$, we
require a finite-dimensional generating subspace $`W`$ and a
degree $`N`$ with $`F_N=R_N`$ in the notation of the
[[node:harish_chandra.osborne_stabilization|stabilization lemma]].

**Lemma.** For finite-dimensional $`\mathfrak g`$ this condition
implies finite generation of $`V`$ over $`U(\mathfrak u)`$.

**Proof.** Apply the stabilization lemma to $`W`$ and $`N`$.
$`\square`$
