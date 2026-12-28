---
id: unitary_shimura.restricted_ray
title: The restricted root ray determined by an interior grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.regular_centralizer
- unitary_shimura.recognize_root_ray
- harish_chandra.real_cartan_eigenvalue
- unitary_shimura.chamber_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedRay
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.restricted_ray
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.restricted_ray
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.restricted_ray
---

# The restricted root ray determined by an interior grading

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Theorem.** Let $`H(y)`$ denote the split embedding of a Cartan
presentation. Suppose $`V\ne0`$ and $`[H(y),V]=\beta(y)V`$ for every real
split direction $`y`$. If $`\mathrm{Re}\beta(\delta)>0`$ for one
interior direction $`\delta`$, then there are a positive restricted
root $`\alpha`$ and $`c>0`$ with $`\beta(y)=c\thinspace y(\alpha)`$ for every $`y`$.

**Proof.** The split coordinates are real linear. The bracket equation
and $`V\ne0`$ imply real linearity of $`\beta`$. Each value of $`\beta`$ is
real by the absolute root calculation. If $`\beta(x)=0`$ for a regular
$`x`$, the centralizer theorem gives $`[H(\delta),V]=0`$, a contradiction.
Apply the recognition lemma to the real functional
$`\mathrm{Re}\beta`$. $`\square`$
