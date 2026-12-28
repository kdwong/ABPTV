---
id: harish_chandra.opposite_action
title: The half trace of the opposite action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_character
- harish_chandra.radical_adjoint
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeAction
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.action_shift
  - Langlands.HarishChandra.Parabolic.Opposite.radical_zero
  - Langlands.HarishChandra.Parabolic.IsRegularDirection.action_difference
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The half trace of the opposite action

**Lemma.** Let $`A,B`$ be opposite parabolics, $`\mathfrak u`$
the radical of $`B`$ and $`Y`$ a Levi element. At any parameter the
normalized action through $`B`$ at $`Y`$ is that through $`A`$ plus
$`\mathrm{tr}(\mathrm{ad}(Y)|_{\mathfrak u})`$. The
action of $`\mathfrak u`$ through $`B`$ vanishes. At a regular direction
the change in either action from parameter zero to one at $`Y`$ is
$`\eta(Y)`$.

**Proof.** The two half traces add to zero. Their difference is
twice the second, the asserted trace. On the radical the Levi
projection vanishes, and the half trace vanishes by unimodularity.
The character change follows by subtraction. $`\square`$
