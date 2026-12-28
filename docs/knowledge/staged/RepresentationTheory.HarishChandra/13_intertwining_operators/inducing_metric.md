---
id: unitary_shimura.inducing_metric
title: The inducing element and its Killing weight
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.inducing_direction
- unitary_shimura.chamber_grading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingMetric
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.inducing_metric
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.inducing_grade
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.inducing_face
---

# The inducing element and its Killing weight

**Proposition.** For every $`\mu\in X_J`$ the element $`J_P(\mu)`$
has Killing weight $`\mu`$ and its split coordinates vanish on the
simple Levi roots. If the grading element $`a`$ has Killing weight
$`\xi`$, then $`\xi\in X_J`$ is strictly positive on the simple
coroots outside $`J`$ and $`J_P(\xi)=a`$.

**Proof.** The first assertion is the defining identity of $`B`$.
The coroot formula and positivity of $`d_i`$ give vanishing of the
split coordinates on the prescribed roots. The weight of $`a`$ is
parabolically positive by the grading proposition. Write $`a=H_x`$
and choose $`\mu`$ with $`B\mu=x`$. Every real linear functional on
$`X`$ takes the same value at $`\mu`$ and $`\xi`$ by the Killing
identities. Hence $`\mu=\xi`$, as required. $`\square`$
