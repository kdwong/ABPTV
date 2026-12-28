---
id: unitary_shimura.split_direction_change
title: Changing the compact directions of a split Cartan
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
- harish_chandra.change_compact_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitDirectionChange
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.changeDirections
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.changeDirections_A
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.changeDirections_apply
---

# Changing the compact directions of a split Cartan

**Definition.** Let the compact Lie algebra be generated over $`\mathbb C`$
by $`Y_i`$ in the real span of the original compact directions.
Replacing the given directions in a split Cartan by $`Y_i`$ leaves
the Cartan decomposition, the split embedding, the dominant weights,
the metric, and the Weyl action unchanged. The compact real form is
the one constructed in [[node:harish_chandra.change_compact_directions|the
change of compact directions]]. In particular its inclusion into the
algebraic group is unchanged.
