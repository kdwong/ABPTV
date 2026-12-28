---
id: unitary_shimura.minimal_relative_weights
title: All ambient weights on the split coordinates of a Cartan presentation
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
- unitary_shimura.regular_centralizer
- harish_chandra.relative_weights
- harish_chandra.ambient_cartan_weights
- harish_chandra.real_cartan_eigenvalue
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalRelativeWeights
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.minimal_relative_weights
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.minimal_relative_weights
---

# All ambient weights on the split coordinates of a Cartan presentation

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Proposition.** Let $`D(v)=eH_0(v,0)`$ be the real split map
of a Cartan presentation. Suppose a complex Lie automorphism
$`\theta`$ reverses $`D`$. For a positive restricted root $`\alpha`$
write $`\gamma_\alpha(v)=v(\alpha)`$. If there is an interior
point $`\delta`$, the ambient Lie algebra is spanned by joint
eigenvectors of $`\mathrm{ad}D`$ with weights zero or
nonzero real multiples of the $`\gamma_\alpha`$.

**Proof.** Use a simultaneous Cartan weight basis of the ambient
Lie algebra. For a basis vector of weight $`\beta`$ the eigenvalue
$`\beta(\delta)`$ is real by reality of the absolute root values
on the real split coordinates. If this value is zero, the
interior centralizer theorem implies that $`\beta`$ vanishes on
all split directions. If it is positive, the restricted ray
theorem gives the desired positive multiple. If it is negative,
apply that theorem to the nonzero image of the vector by
$`\theta`$. Its weight is $`-\beta`$, since $`\theta D=-D`$.
This gives the required negative multiple. $`\square`$
