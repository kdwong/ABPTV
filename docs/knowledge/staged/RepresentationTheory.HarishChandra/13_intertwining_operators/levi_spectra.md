---
id: unitary_shimura.levi_spectra
title: The minimal Levi radicals as spectral subspaces
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_radicals
- unitary_shimura.restricted_perturbation
- harish_chandra.projected_signs
- harish_chandra.three_signs
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.LeviSpectra
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.levi_spectra
---

# The minimal Levi radicals as spectral subspaces

**Proposition.** In the situation of the preceding lemma, let
$`y`$ take strictly positive values on all simple restricted roots.
The spans of $`N,M`$ are exactly the positive and negative spectral
subspaces of $`\mathrm{ad}H_y`$ in the common Levi. Together
with the joint split centralizer they form a direct sum.

**Proof.** The signs on the two ambient minimal radicals follow
from the restricted weight equations. Projection gives the same
signs for the two minimal radicals in the Levi. The joint
centralizer lies in the kernel. The spanning lemma and the
separation of spectral subspaces now imply the assertion.
$`\square`$
