---
id: harish_chandra.compact_ordinary
title: The ordinary comparison in the compact realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_comparison
- harish_chandra.transfer_line
- harish_chandra.standard_finiteness
- harish_chandra.compact_comparison
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompactOrdinary
  declarations:
  - Langlands.HarishChandra.Parabolic.compact_ordinary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ordinary comparison in the compact realization

**Theorem.** Let two compact realizations of opposite normalized inductions satisfy the hypotheses of the ordinary comparison theorem. Each nonzero morphism $`T`$ between them spans the space of morphisms. Its image is a simple Harish-Chandra module and is the least nonzero submodule of the target. For every simple quotient map $`q`$ of the source there is a unique isomorphism $`\alpha`$ of the quotient with the image such that $`\alpha q=T`$.

**Proof.** Transport the given morphism to the algebraic inductions and apply ordinary comparison. Transport the greatest kernel, least image and scalar uniqueness back. Compact admissibility follows by restriction and evaluation. Since the kernel contains all proper submodules, every vector outside it generates the source as a pair module. Finite generation over the enveloping algebra follows from local finiteness on the compact group. The universal property follows by identifying the two kernels. $`\square`$
