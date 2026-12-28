---
id: unitary_shimura.chamber_grading
title: The Killing parameter is determined by the Cartan chamber
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_coordinates
- unitary_shimura.grading_weight
- unitary_shimura.compatible_cartans
- harish_chandra.real_cartan_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberGrading
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.grading
---

# The Killing parameter is determined by the Cartan chamber

**Theorem.** The grading $`a`$ of a Cartan chamber determines a
unique weight $`\zeta`$ vanishing on the simple Levi coroots
and strictly positive on the remaining simple coroots such that

$$
 \kappa_{\mathfrak g}(a,H(y,z))=y(\zeta)+\mathrm i z(\zeta)
 \quad\text{for all } y,z\in X^* .
$$

**Proof.** Restrict the ambient Killing form to the
semisimple ideal. Its values on real split coordinates are
real by the root trace formula. The minimal wall
representatives yield reflection invariance, so the squared
coroot lengths give the required coroot pairings. Apply the
proposition on the weight of a split grading and identify
the two Killing forms by the ideal embedding. $`\square`$
