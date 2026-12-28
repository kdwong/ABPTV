---
id: harish_chandra.change_compact_directions
title: The compact real form with a different family of directions
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_tangent_sum
- harish_chandra.compact_path_change
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.ChangeCompactDirections
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.changeDirections
  - Langlands.HarishChandra.Jacquet.CompactRealForm.changeDirections_apply
---

# The compact real form with a different family of directions

**Definition.** Given compact directions $`Z_j`$, take a finite family
$`Y_i`$ in the real span of the $`Z_j`$ such that the complex span of the
$`Y_i`$ contains all the $`Z_j`$. The compact real form with directions
$`Y_i`$ has the same compact group, inclusion, and Haar probability.
The tangent curves and the short paths exist by
[[node:harish_chandra.compact_tangent_sum|addition of velocities]]
and [[node:harish_chandra.compact_path_change|change of directions]].
