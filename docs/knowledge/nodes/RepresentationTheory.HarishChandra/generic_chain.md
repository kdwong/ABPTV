---
id: harish_chandra.generic_chain
title: Generic equivalence along a chain of parabolics
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_along
- harish_chandra.generic_wall
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericChain
  declarations:
  - Langlands.HarishChandra.generic_chain
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic equivalence along a chain of parabolics

**Lemma.** Let $`\pi_i(z)`$ be representations indexed by a set with a relation $`\mathcal R`$. Assume $`\pi_i(z)`$ and $`\pi_j(z)`$ are generically equivalent along $`w`$ whenever $`i\mathcal R j`$. Then they are generically equivalent along $`w`$ whenever there is a finite chain of such relations from $`i`$ to $`j`$.

**Proof.** The relation of generic equivalence is reflexive by the identity map. For transitivity intersect the two generic sets and compose the two isomorphisms at each point of the intersection. Induction on the length gives the result. $`\square`$
