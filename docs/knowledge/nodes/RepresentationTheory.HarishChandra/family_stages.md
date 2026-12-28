---
id: harish_chandra.family_stages
title: Evaluation by stages is independent of the parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.is_compact_family
- harish_chandra.induction_stages
- harish_chandra.compact_stages
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.FamilyStages
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.stages
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation by stages is independent of the parameter

Let a parabolic be obtained by refining the Levi of a larger
parabolic. Suppose the projection and inclusion maps commute, the
nilradical is the sum of the outer and inner nilradicals, and the
inducing characters add under pullback. Fix simultaneous compact
realizations of the direct induction, of the inner induction, and
of the outer induction from the latter.

**Proposition.** There exists a single compact Levi morphism $`a`$
from the direct realization to the inner realization, making the
direct family a compact realization of the outer induction. Inner
evaluation composed with $`a`$ is direct evaluation.

**Proof.** For each parameter, compare both the direct and iterated
realizations with the algebraic direct induction. The resulting
isomorphism from direct to iterated induction intertwines the compact
group. Composing it with both evaluations gives direct evaluation.
All these isomorphisms agree as linear maps by separation of the
iterated realization by compact translates of the composite
evaluation. Compose this fixed isomorphism with the outer evaluation.
The normalized covariance, separation and fullness follow from the
corresponding assertions for the iterated realization. $`\square`$
