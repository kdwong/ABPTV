---
id: unitary_shimura.chamber_coordinates
title: Real and complex coordinates of the split Cartan in a chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.cartan_chamber
- unitary_shimura.complex_split_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.coordinates
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.coordinates
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.coordinates
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.positive_base
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.positive_base
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.positive_base
---

# Real and complex coordinates of the split Cartan in a chamber

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Lemma.** For the split coordinates $`Z`$ of a Cartan presentation
the real part of the inclusion is real linear,
$`Z(y,z)=Z(y,0)+\mathrm i Z(z,0)`$, and every complex root
takes real values on $`Z(y,0)`$. There is a complex simple
system each of whose roots restricts on $`Z(y,0)`$ to zero
or a nonnegative multiple of a positive restricted root.

**Proof.** Apply the linearity lemma to the restrictions
of the simple roots in the compatible complex base. Evaluate
the restrictions on $`(y,0)`$ to obtain the last assertion.
$`\square`$
