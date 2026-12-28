---
id: harish_chandra.central_image
title: Greatest kernels and least images under inflation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_action
- harish_chandra.central_system
- harish_chandra.standard_finiteness
- harish_chandra.simple_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CentralImage
  declarations:
  - Langlands.HarishChandra.central_greatest
  - Langlands.HarishChandra.central_least
  - Langlands.HarishChandra.central_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Greatest kernels and least images under inflation

**Theorem.** Suppose a morphism $`T:V\to W`$ of algebraic pair
modules has greatest proper kernel and least nonzero image, and
every morphism from $`V`$ to $`W`$ is a unique scalar multiple of $`T`$.
Inflate both actions through the same surjective Lie homomorphism
and add the same character, retaining the compact actions. If the
resulting actions are compatible with the enlarged pair and $`V`$
has finite compact multiplicities, then the three assertions still
hold. The new source and image are Harish-Chandra modules, the
image is simple, and every simple quotient of the new source is
uniquely isomorphic to the image compatibly with the quotient maps.

**Proof.** The underlying map, kernel and image are unchanged.
Descend each submodule of either new action by
[[node:harish_chandra.central_action]]. The two extremal assertions
follow at once. Use [[node:harish_chandra.central_system]] for
scalar uniqueness. Apply [[node:harish_chandra.simple_image]] and
[[node:harish_chandra.standard_finiteness]] to the new actions.
$`\square`$
