---
id: harish_chandra.reversing_character
title: The character transported by a grading reversal
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_conjugation
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ReversingCharacter
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.conjugate_character
---

# The character transported by a grading reversal

**Lemma.** Assume that $`k`$ conjugates the compact Levi group to itself and acts on the Levi Lie algebra by $`f`$. If $`\nu`$ is a Lie character invariant under the compact Levi and vanishing on its Lie algebra, then $`\nu\circ f`$ has both properties.

**Proof.** The adjoint actions on the Levi satisfy $`f\mathrm{Ad}(h)=\mathrm{Ad}(khk^{-1})f`$. Moreover $`f`$ maps each compact Levi direction into the intersection of the parabolic and the compact Lie algebra. By the intersection property this is the compact Levi Lie algebra. Applying $`\nu`$ proves both assertions. $`\square`$
