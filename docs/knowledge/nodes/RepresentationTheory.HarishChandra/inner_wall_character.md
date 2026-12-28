---
id: harish_chandra.inner_wall_character
title: The scaled character line of the inner Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_square
- harish_chandra.grading_character
- harish_chandra.grading_stabilizer
- harish_chandra.rescale_grading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.InnerWallCharacter
  declarations:
  - Langlands.HarishChandra.Parabolic.WallDirection.inner_character
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The scaled character line of the inner Levi

**Proposition.** In the notation of the wall direction let
$`r=p/q`$. Suppose the inner parabolics are opposite with grading
$`b`$, the compact centralizer of $`d=nb`$ is the compact group of $`M`$,
and the symmetric decomposition for $`L`$ is given. For every
compatible base character $`\nu_0`$ there is a compatible grading line
$`\mu_t`$ for $`rb`$ with $`\mu_0=\nu_0`$.

**Proof.** Positive rescaling preserves the opposite parabolics.
Since $`d`$ is in the derived algebra, the stabilizer of its Killing
functional equals its centralizer. Nonzero rescaling preserves the
stabilizer and orthogonality to the compact algebra. Apply the
existence theorem for a grading line. $`\square`$
