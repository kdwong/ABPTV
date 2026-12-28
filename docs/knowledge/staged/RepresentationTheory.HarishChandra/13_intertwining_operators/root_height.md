---
id: unitary_shimura.root_height
title: An integral split grading of the given minimal radical
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.root_split_maps
- unitary_shimura.regular_centralizer
- unitary_shimura.minimal_positive_space
- unitary_shimura.chamber_coordinates
- harish_chandra.integral_cartan_difference
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootHeight
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.cartan_difference
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.root_height
---

# An integral split grading of the given minimal radical

**Proposition.** Assume a compatible Cartan refinement with a Cartan involution $`\theta`$ fixing the compact algebra and negating the real split subspace. Suppose one strictly positive split element acts with positive real parts on the given radical. Write $`D(x)=H_0(x,0)`$. There exists $`T\in\mathrm{span}_{\mathbb C}D(V)`$ such that

$$
 \mathfrak n_{eT}=\mathrm{im}\thinspace i
$$

and every positive real eigenvalue of $`\mathrm{ad}(eT)`$ is a positive integer.

**Proof.** Each element $`U`$ of the absolute Cartan decomposes into a compact element and a split element. Consequently $`\theta`$ preserves its embedded image and $`jU-\theta(jU)`$ is twice the split term. Fix a strictly positive real split coordinate $`\delta`$. Its Cartan lift is dominant for the compatible absolute base and has real root values. Every vector centralizing $`eD(\delta)`$ centralizes the whole split subspace. Apply the integral Cartan difference proposition, followed by the identification of the minimal radical with the positive subspace of $`eD(\delta)`$. $`\square`$
