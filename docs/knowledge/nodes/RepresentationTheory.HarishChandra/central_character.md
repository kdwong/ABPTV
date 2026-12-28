---
id: harish_chandra.central_character
title: Compact compatibility of a projected inducing character
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_projection
- harish_chandra.central_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.CentralCharacter
  declarations:
  - Langlands.HarishChandra.Parabolic.projected_character
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact compatibility of a projected inducing character

**Lemma.** In the character identity of
[[node:harish_chandra.central_family]], assume that $`s`$ is a
projection of pairs and that $`\nu_z,\chi,c_z`$ are invariant and
vanish on their respective compact Lie algebras. Then $`\nu_{1,z}`$
is invariant under the compact Levi and vanishes on its Lie algebra.

**Proof.** Lift a Levi element to the enlarged parabolic. Apply
the identity first to the lift and then to its compact translate.
Its projection translates by the same compact element. All terms
except $`\nu_{1,z}`$ agree and hence its two values agree as well.
On the image of the compact Lie algebra the other terms vanish.
$`\square`$
