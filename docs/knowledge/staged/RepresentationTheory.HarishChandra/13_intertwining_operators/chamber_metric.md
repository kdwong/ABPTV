---
id: unitary_shimura.chamber_metric
title: Killing duality for every restricted parameter
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.split_metric_dual
- unitary_shimura.chamber_coordinates
- unitary_shimura.chamber_grading
- harish_chandra.ideal_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberMetric
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.metric_dual
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.metric_dual
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.metric_dual
---

# Killing duality for every restricted parameter

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Proposition.** In real split coordinates $`H_y`$ of a Cartan
presentation the ambient Killing form determines a real linear
isomorphism $`B:X\to X^*`$ satisfying

$$
 \kappa(H_{B\mu},H_y)=y(\mu),\qquad
 2\langle\mu,\alpha_i^\vee\rangle=d_i(B\mu)(\alpha_i)
$$

for all $`\mu,y`$ and each simple root $`\alpha_i`$, with $`d_i>0`$.

**Proof.** Restrict the ambient Killing form to the semisimple
ideal. In the chosen Cartan the trace form is real on the real
split directions. The reflection formula for the coroot and
positivity of its squared length give the required simple root
identities for the form. Apply the real Killing isomorphism
proved above. $`\square`$
