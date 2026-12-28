---
id: harish_chandra.joint_diagonal
title: A single basis for commuting semisimple maps
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.torsion_decomposition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.JointDiagonal
  declarations:
  - Langlands.HarishChandra.Osborne.joint_diagonal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A single basis for commuting semisimple maps

**Lemma.** A commuting family of semisimple endomorphisms of a finite-dimensional complex vector space admits a simultaneous eigenbasis.

**Proof.** The simultaneous generalized eigenspaces span, since the operators commute and each has split characteristic polynomial. For each member of the family its generalized eigenspaces coincide with its eigenspaces by semisimplicity. Thus the union of the simultaneous eigenspaces spans. Choose a maximal linearly independent subset of this union. Its vectors form the required basis. $`\square`$
