---
id: harish_chandra.transport_vanishing
title: Vanishing from every proper submodule under a change of realization
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.proper_maps
- harish_chandra.intertwiner_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransportVanishing
  declarations:
  - Langlands.HarishChandra.transport_vanishing
---

# Vanishing from every proper submodule under a change of realization

**Lemma.** Suppose that $`a:V\to V'`$ and $`b:W\to W'`$ are isomorphisms of representations. If every map from a proper submodule of $`V`$ to $`W`$ vanishes, then every map from a proper submodule of $`V'`$ to $`W'`$ vanishes.

**Proof.** For $`S'\subsetneq V'`$ consider $`a^{-1}S'\subsetneq V`$. Given $`f:S'\to W'`$, the map $`b^{-1}fa`$ on $`a^{-1}S'`$ vanishes by hypothesis. Since $`a`$ maps that submodule onto $`S'`$ and $`b^{-1}`$ is injective, $`f=0`$. $`\square`$
