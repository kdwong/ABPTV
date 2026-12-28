---
id: harish_chandra.split_family_twist
title: The affine equations for split twists
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_family
- harish_chandra.osborne_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitTwist
  declarations:
  - Langlands.HarishChandra.Parabolic.gradingTwist_apply
  - Langlands.HarishChandra.Parabolic.gradingTwist_zero
  - Langlands.HarishChandra.Parabolic.gradingTwist_affine
  - Langlands.HarishChandra.Parabolic.gradingTwist_fixed
  - Langlands.HarishChandra.Parabolic.gradingTwist_compact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The affine equations for split twists

**Proposition.** For every split family, the characters $`\nu_z`$
take value $`\nu_0`$ at the origin. For each $`X`$ the function
$`z\mapsto \nu_z(X)-\nu_0(X)`$ is complex linear. If $`\nu_0`$ is
invariant under the compact Levi and vanishes on its Lie algebra,
then every $`\nu_z`$ has both properties.

**Proof.** Linearity follows from the defining formula and
bilinearity of the Killing form. Compact invariance follows from
equivariance of the Levi inclusion, invariance of the Killing form
and fixedness of $`A(z)`$. The compact differential maps into the
ambient compact algebra, orthogonal to $`e A(z)`$. $`\square`$
