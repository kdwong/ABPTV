---
id: unitary_shimura.graded_minimal_radical
title: The restricted weights of a positively graded minimal radical
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.restricted_ray
- harish_chandra.cartan_weight_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedMinimalRadical
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.graded_minimal_radical
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.graded_minimal_radical
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.graded_minimal_radical
---

# The restricted weights of a positively graded minimal radical

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Proposition.** Let $`\mathfrak u`$ be the minimal radical of a
Cartan presentation with split embedding $`H`$. Suppose that at one interior
point $`\delta`$ every eigenvalue of $`\mathrm{ad}H(\delta)`$ on
$`\mathfrak u`$ has strictly positive real part. Then $`\mathfrak u`$ is
spanned by a set of simultaneous eigenvectors whose weights are
positive multiples of positive restricted roots for $`H`$.

**Proof.** The Cartan refinement spans the radical by its nonzero
simultaneous weight vectors. Each of these vectors satisfies the
positivity hypothesis at $`\delta`$. Apply the restricted root ray
theorem to each vector. $`\square`$
