---
id: harish_chandra.inner_group_centre
title: The inner adjoint group fixes the enveloping centre
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inner_group
- harish_chandra.enveloping_exp
- harish_chandra.derived_centre
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InnerGroupCentre
  declarations:
  - Langlands.HarishChandra.nilpotent_ad_bracket
  - Langlands.HarishChandra.enveloping_comp
  - Langlands.HarishChandra.enveloping_identity
  - Langlands.HarishChandra.inner_group_centre
  - Langlands.HarishChandra.inner_compact_centre
---

# The inner adjoint group fixes the enveloping centre

**Theorem.** Each element $`a`$ of the inner group is a Lie
algebra automorphism and its canonical extension to the
enveloping algebra fixes every central element. In particular,
if the compact action on the embedded semisimple ideal of a pair
takes values in the inner group, the invariance hypothesis of
the central character lemma holds for the entire compact group.

**Proof.** For a generator, the derivation law and the
exponential formula on tensor products imply preservation of
the bracket. The preceding proposition proves invariance of
the centre. Extension to the enveloping algebra commutes with
composition and preserves the identity, by the universal property.
It follows that preservation of brackets and pointwise fixation
of the centre pass to all products and inverses. Apply the
result to every compact element. $`\square`$
