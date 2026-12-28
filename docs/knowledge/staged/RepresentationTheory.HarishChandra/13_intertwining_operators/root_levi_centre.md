---
id: unitary_shimura.root_levi_centre
title: The action of the compact Levi on its noncompact centre
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.root_split_maps
- unitary_shimura.presentation_reflections
- unitary_shimura.presentation_fixed_face
- harish_chandra.regular_split_sign
- harish_chandra.graded_semisimple
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RootLeviCentre
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.central_vanishing
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.levi_negative_fixed
---

# The action of the compact Levi on its noncompact centre

**Proposition.** Suppose a compatible Cartan refinement has an involution $`\theta`$ fixing $`\mathfrak k`$ and negating the split subspace, and an interior split grading with positive subspace the given minimal radical. For a pair of opposite parabolics the compact Levi group acts trivially on

$$
 \lbrace Z\in\mathfrak z(\mathfrak l)\mid \theta(eZ)=-eZ\rbrace.
$$

**Proof.** The embedded central element commutes with the split grading. By the intersection lemma it is a complex split element, say $`eZ=E(x)+iE(y)`$. For $`j\in J`$ choose a nonzero vector of restricted weight $`\alpha_j`$. Since $`\alpha_j`$ vanishes on the parabolic grading, the vector belongs to the Levi. Centrality gives $`x(\alpha_j)+iy(\alpha_j)=0`$. Thus both $`x`$ and $`y`$ vanish on every simple Levi root. Every compact Levi element fixes the parabolic grading, hence fixes $`E(x)`$ and $`E(y)`$ by the pointwise face stabilizer theorem. Injectivity of $`e`$ completes the proof. $`\square`$
