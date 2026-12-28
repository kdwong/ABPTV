---
id: unitary_shimura.cartan_root_data
title: Compatible Cartan and restricted root data of a standard parabolic
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.parabolic_splitting
- harish_chandra.cartan_refinement
- harish_chandra.inner_group
- unitary_shimura.split_variables
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanChamber
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData
---

# Compatible Cartan and restricted root data of a standard parabolic

**Definition.** For a splitting $`A`$ of a parabolic with Levi inclusion $`e`$, fix a central grading $`a`$, a restricted root system $`R`$ with base $`b`$ and a Levi subset $`J`$. Fix also a Lie homomorphism $`i`$ with image the minimal positive radical and a subset $`N`$ of the Levi. The compatible Cartan and restricted root data consist of the following objects and conditions.

* The complex span of the image of $`i`$ equals the sum of the span of the positive directions of $`A`$ and $`e(\mathrm{span}_{\mathbb C}N)`$. We denote this space by $`\mathfrak u`$.

* The complexified split coordinates $`H`$ in the Levi, with
$`\mathfrak g=\mathfrak k+\mathfrak u+\mathrm{im}H`$, and a
grading $`a=H(x,0)`$ positive off the Levi. For each simple restricted reflection $`s`$ require
that there exist $`k\in K`$ such that for every
complexified split coordinate $`z`$,
$`\mathrm{Ad}(k)eH(z)=eH(s^*z).`$
Here $`s^*`$ acts on both real and imaginary parts by precomposition
with $`s`$, as in [[node:unitary_shimura.split_variables]].

* A semisimple summand containing these split coordinates and a
Cartan refinement as in [[node:harish_chandra.cartan_refinement]].
The Cartan and the positive root spaces lie in the parabolic.
The inclusion of the semisimple summand is injective and the
remaining summand centralizes its image. The compact adjoint action
on the semisimple summand takes values in [[node:harish_chandra.inner_group]].
The Cartan is the sum of the compact part and the complex
span of the split part. For a compatible complex base, every
complex simple root restricts to the complex extension of zero
or of a nonnegative multiple of a positive restricted root.
Each simple restricted root occurs as the restriction of a complex
root.

The chosen simple reflection representatives act on the split coordinates. There is no prescribed action on the inducing module.
