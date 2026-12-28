---
id: harish_chandra.compact_real_form
title: A compact real form of the complex algebraic group
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_real_restriction
- harish_chandra.compact_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# A compact real form of the complex algebraic group

**Definition.** For the algebraic group $`K`$ and a finite family of compact directions $`Y_j`$, take a compact Hausdorff topological group $`L`$ with a bi-invariant Borel probability measure positive on nonempty open sets. Require an injective homomorphism $`a:L\to K`$ such that restriction of regular functions gives an injection into $`C(L,\mathbb C)`$ with image closed under conjugation. Require the compact direction condition at $`1`$ for the invariant derivations $`Y_j`$ on the coordinate algebra.
