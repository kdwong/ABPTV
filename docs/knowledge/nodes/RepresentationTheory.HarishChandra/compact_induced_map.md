---
id: harish_chandra.compact_induced_map
title: Infinitesimal covariance of induction on compact sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_frobenius
- harish_chandra.is_compact_family
- harish_chandra.evaluation_surjective
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactInducedMap
  declarations:
  - Langlands.HarishChandra.Parabolic.compact_induced_lie
  - Langlands.HarishChandra.Parabolic.compact_induced_onto
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal covariance of induction on compact sections

**Proposition.** Let $`r,q`$ be the compact evaluations of two normalized inductions with the same outer parabolic and character. Let $`B,F`$ intertwine the outer and inner compact actions respectively and satisfy $`qB=Fr`$. Whenever $`F`$ intertwines the inducing infinitesimal actions, $`B`$ intertwines the outer infinitesimal actions. The evaluation $`r`$ is onto for every inducing pair module.

**Proof.** The identity $`qB=Fr`$ implies the parabolic covariance of $`qB`$ by the identical twists. Thus Frobenius reciprocity gives a simultaneous intertwiner with the same evaluation. The two operators agree by separation by translates. Surjectivity follows from the existence of compact sections with prescribed value at the identity. $`\square`$
