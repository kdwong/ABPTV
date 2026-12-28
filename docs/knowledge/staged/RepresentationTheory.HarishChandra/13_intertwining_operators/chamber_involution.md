---
id: unitary_shimura.chamber_involution
title: The negative eigenspace on a Cartan chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.chamber_coordinates
- harish_chandra.grading_stabilizer
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberInvolution
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.negative_derived
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.negative_derived
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.negative_derived
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.split_coordinates
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.split_coordinates
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.split_coordinates
---

# The negative eigenspace on a Cartan chamber

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Proposition.** Let $`\theta`$ be a complex linear Lie automorphism
which fixes the embedded compact algebra pointwise. Let $`H(x)`$ be the
embedded split element of the Cartan presentation $`C`$. The negative
eigenspace of $`\theta`$ lies in $`[\mathfrak g,\mathfrak g]`$, and the
map $`x\mapsto-H(x)`$ is real linear with abelian complex span.

**Proof.** In the minimal sum both the split subspace and the
nilradical lie in the image of the specified semisimple Lie algebra.
Thus for every $`v`$ there is a compact $`k`$ with $`v-k`$ in that image.
Both $`v-k`$ and $`\theta(v-k)`$ belong to the derived ideal, by
perfectness. If $`\theta v=-v`$, their difference is $`2v`$.

Real linearity follows by applying the coordinate theorem in the
absolute Cartan subalgebra. The image of that Cartan is abelian.
Bilinearity of the Lie bracket extends commutativity to the
complex span. $`\square`$
