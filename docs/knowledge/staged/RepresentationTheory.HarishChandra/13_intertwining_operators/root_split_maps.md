---
id: unitary_shimura.root_split_maps
title: The split maps of a Cartan refinement in the two Lie algebras
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.chamber_involution
- unitary_shimura.minimal_positive_space
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootSplitMaps
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.split_maps
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.complex_split_levi
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.positive_sum
---

# The split maps of a Cartan refinement in the two Lie algebras

**Lemma.** In a compatible Cartan refinement, the maps $`D(x)=H_0(x,0)`$ and $`E(x)=eD(x)`$ are real linear with abelian images. The split coordinates satisfy $`H_0(x,y)=D(x)+iD(y)`$. Whenever the positive subspace of $`E(\delta)`$ is the image of $`i`$, each $`X\in\mathfrak g`$ admits an expression

$$
 X=E(x)+iE(y)+Y+U,\qquad Y\in\mathfrak n_{E(\delta)},\quad U\in\mathfrak k .
$$

**Proof.** The assertions on the ambient split map and the decomposition of the complex coordinates were proved for the Cartan refinement. The injectivity of the Levi embedding gives the corresponding assertions for the Levi. Substitute in the sum of the split, positive, and compact subspaces. $`\square`$
