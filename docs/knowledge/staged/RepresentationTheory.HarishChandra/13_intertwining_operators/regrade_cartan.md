---
id: unitary_shimura.regrade_cartan
title: Cartan refinements for equal parabolic graphs
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_chamber
- harish_chandra.graded_comparison
- unitary_shimura.inducing_direction
- harish_chandra.graded_nilradical
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RegradeCartan
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.regrade
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.same_directions
---

# Cartan refinements for equal parabolic graphs

**Theorem.** Suppose two pairs of parabolic splittings over the
same Levi embedding are opposite with the same grading. A Cartan
refinement of the first positive splitting yields a refinement of
the other positive splitting with unchanged split coordinates,
minimal nilradical and Levi nilradical. Two such refinements with
equal split coordinates have the same inducing direction map.

**Proof.** Both embedded nilradicals are the sum of the same
positive eigenspaces. Use the isomorphism of the two graded
graphs for the parabolic lifts, which preserves their Levi
components. Keep the remaining Cartan, Iwasawa, and compact
coordinates. For the last assertion each inverse metric
identification is an isomorphism onto the real split coordinate
space. If the two identifications send $`\mu,\nu`$ to the same
coordinate, pairing with each split element gives
$`y(\mu)=y(\nu)`$ for all $`y\in X^*`$. Thus $`\mu=\nu`$, which
proves equality of the identifications and hence of the inducing
directions. $`\square`$
