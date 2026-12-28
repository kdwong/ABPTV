---
id: unitary_shimura.chamber_half_sum_exists
title: The restricted half sum in the inducing Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_iwasawa
- unitary_shimura.cartan_chamber
- harish_chandra.radical_projection
- harish_chandra.half_sum_exists
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberHalfSumExists
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.exists_unique_half_sum
---

# The restricted half sum in the inducing Levi

**Proposition.** In a Cartan chamber with compatible restricted
Iwasawa coordinates and opposite parabolic, there exists a unique
real restricted weight $`\rho_M`$ giving the half trace on the
minimal radical of the inducing Levi.

**Proof.** Project the generators of the ambient minimal radical
onto the Levi along the two parabolic radicals. The ambient
minimal radical is the sum of the first parabolic radical and
the embedded minimal Levi radical. Its projection therefore has
precisely the latter image. The projection commutes with the
Levi action and the ambient generators have real restricted
weights. The preceding lemma applies. $`\square`$
