---
id: harish_chandra.radical_projection
title: The linear projection along the two parabolic radicals
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.opposite_decomposition
- harish_chandra.jacquet_roots
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalProjection
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.radical_projection
---

# The linear projection along the two parabolic radicals

**Lemma.** Let $`P,\bar P`$ be opposite parabolics with common Levi
$`L`$ and inclusion $`j:\mathfrak l\to\mathfrak g`$. There is a linear
map $`p:\mathfrak g\to\mathfrak l`$ with $`pj=1`$, vanishing on both
parabolic radicals. The projection commutes with the adjoint
action of the Levi.

**Proof.** Decompose $`\mathfrak g=\bar{\mathfrak p}\oplus \mathfrak n_P`$. Follow projection onto $`\bar{\mathfrak p}`$ by its
Levi projection. The composite is the identity on the embedded
Levi and annihilates both radicals by construction. Its restriction to either
parabolic is the Levi projection, a Lie homomorphism. Thus
commutation with the Levi holds on both parabolics, hence on
their sum. $`\square`$
