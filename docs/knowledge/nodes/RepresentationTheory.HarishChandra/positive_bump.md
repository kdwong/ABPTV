---
id: harish_chandra.positive_bump
title: A nonnegative continuous function of integral one
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.resolvent_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PositiveBump
  declarations:
  - Langlands.HarishChandra.Jacquet.positive_bump
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A nonnegative continuous function of integral one

**Lemma.** Suppose $`L`$ is a compact Hausdorff space with a finite Borel measure positive on nonempty open sets. For any neighborhood $`U`$ of $`e\in L`$ there exists a nonnegative continuous real function on $`L`$, zero off $`U`$, of integral one.

**Proof.** Take an open neighborhood inside $`U`$ and by Urysohn's lemma a continuous function with values in $`[0,1]`$, equal to one at $`e`$ and zero outside the smaller neighborhood. The integral is positive since the set of nonzero values is open and nonempty. Divide by the integral. $`\square`$
