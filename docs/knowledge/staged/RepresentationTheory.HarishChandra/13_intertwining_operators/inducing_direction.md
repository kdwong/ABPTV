---
id: unitary_shimura.inducing_direction
title: The split element of a real inducing parameter
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.chamber_metric
- unitary_shimura.weyl_levi_chamber
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingDirection
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.inducingDirection
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.inducingDirection
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.inducingDirection
---

# The split element of a real inducing parameter

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Definition.** For a Cartan presentation or a chamber let $`B`$ denote the real
Killing isomorphism characterized by
$`\kappa(H_{B\mu},H_y)=y(\mu)`$. Write

$$
 X_J=\lbrace\mu\in X:\langle\mu,\alpha_i^\vee\rangle=0
                       \text{ for all }i\in J\rbrace.
$$

The real inducing direction of $`\mu\in X_J`$ is $`J_P(\mu)=H_{B\mu}`$
in the Levi algebra. The map $`J_P`$ is real linear by linearity of
the split coordinates and of $`B`$.
