---
id: unitary_shimura.reductive_standard_modules
title: The Langlands image and Weyl products with split central factors
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.frame_standard_modules
- harish_chandra.central_family
- harish_chandra.central_character
- harish_chandra.central_image
- harish_chandra.central_system
- unitary_shimura.weyl_products
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ReductiveStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.reductive_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands image and Weyl products with split central factors

**Theorem.** Suppose the hypotheses of
[[node:unitary_shimura.frame_standard_modules]] hold for the
pair after removal of a split central summand. Suppose the enlarged
ambient and Levi pairs project onto those pairs with the same
compact groups, and each enlarged parabolic has a compatible
projection identifying nilradicals. Let the enlarged Levi
representation act by the original representation and a compatible
central character. Suppose the difference of the inducing actions
on the two parabolics, including their twists, is the restriction
of a common character of the enlarged Lie algebra invariant under
the compact group and zero on its Lie algebra. Allow this character
to depend on the parameter.

Then the enlarged inducing representation is irreducible and
admissible. All enlarged twists are invariant and trivial on compact directions. Its normalized standard intertwining system has the
same length-additive Weyl products. The long operator has greatest
proper kernel and least nonzero image, spans the full space of
intertwiners, and realizes the irreducible Langlands quotient.
The source and image are Harish-Chandra modules. Every irreducible
quotient map determines a unique isomorphism from its target to
this image compatible with the two maps.

**Proof.** Apply [[node:unitary_shimura.frame_standard_modules]]
before inflation. The compact realizations with their common
scalar character are the enlarged normalized inductions by
[[node:harish_chandra.central_family]]. The assertion on the twists follows by [[node:harish_chandra.central_character]]. Their standard system
is given by [[node:harish_chandra.central_system]], with unchanged
product and specialization equations. Apply
[[node:unitary_shimura.weyl_products]] and
[[node:harish_chandra.central_image]]. Simplicity of the Levi
module follows by descent of stable subspaces. Admissibility
uses only the unchanged compact action. $`\square`$
