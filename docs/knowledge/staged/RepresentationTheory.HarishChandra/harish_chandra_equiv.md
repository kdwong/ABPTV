---
id: harish_chandra.harish_chandra_equiv
title: The Harish-Chandra property under change of realization
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.serre
- harish_chandra.finite_generation_equiv
- harish_chandra.pair_actions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraEquiv
  declarations:
  - Langlands.HarishChandra.GK.harish_chandra_equiv
---

# The Harish-Chandra property under change of realization

**Lemma.** Let $`V`$ be a Harish-Chandra module for the pair
$`(\mathfrak g,K)`$ and let $`X`$ be a $`(\mathfrak g,K)`$-module.
If there is an isomorphism $`V\to X`$ of the two simultaneous
representations, then $`X`$ is a Harish-Chandra module.

**Proof.** Restriction of the isomorphism to $`K`$ gives a surjective
map from an admissible semisimple $`K`$-module. Thus each multiplicity
space of $`X`$ is a quotient of a finite-dimensional space. The images
of a finite set of generators of $`V`$ generate $`X`$ over the enveloping
algebra. $`\square`$
