---
id: harish_chandra.generic_induction
title: Generic irreducibility from the compact orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.levi_limit
- harish_chandra.compact_limit
- harish_chandra.countable_induction
- harish_chandra.evaluation_surjective
- harish_chandra.compact_realization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.generic_induction
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.generic_induction_of_countable
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic irreducibility from the compact orbit

Suppose $`E`$ is an irreducible admissible Levi module and let
$`V_z`$ be its normalized inductions on a common compact realization
along an affine spectral line. Write $`F_X`$ for the centered
coordinates of the orbit of the direction. Assume that they
generate the regular functions on $`H\backslash K`$ and that each
$`F_Y`$ for $`Y\in\mathfrak l`$ belongs to the square of the ideal of
the identity coset.

**Theorem.** The set of $`z\in\mathbb C`$ for which $`V_z`$ is
reducible is countable.

**Proof.** Compact restriction and closedness of the compact
embedding give surjectivity of evaluation and admissibility.
The inducing module has countable dimension by simplicity.
Evaluation embeds the compact sections in the tensor product of
the countably spanned coordinate ring with the inducing module.
The coordinate lifts and generation give every scalar multiplier
at infinity. Recovery of the Levi action on the fiber gives
irreducibility at infinity. Apply the generic simplicity theorem
at the reciprocal parameter zero. $`\square`$
