---
id: harish_chandra.transfer_line
title: The long image is independent of the compact realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_comparison
- harish_chandra.intertwiner_transport
- harish_chandra.simple_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransferLine
  declarations:
  - Langlands.HarishChandra.transport_least
  - Langlands.HarishChandra.transfer_line
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The long image is independent of the compact realization

Suppose that $`T:V\to W`$ spans the space of morphisms and has
the greatest proper submodule of $`V`$ as kernel and the least
nonzero submodule of $`W`$ as image. For any
isomorphisms of the source and target with other realizations,
each nonzero morphism $`U`$ in those realizations has the same
properties, and its image is irreducible.

**Proof.** Conjugation by the given isomorphisms is linear,
with inverse given by the inverse isomorphisms. The conjugate
of $`T`$ has the greatest proper kernel and least nonzero image since the
isomorphisms identify the submodule lattices. Every nonzero
multiple has the same kernel and image. The first isomorphism theorem
gives the image assertion. $`\square`$
