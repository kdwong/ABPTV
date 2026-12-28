---
id: unitary_shimura.original_cover_identity_root_data
title: Original normalized rotations on the covered compact identity component
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.cartan_fixed_differential
  - unitary_shimura.normalized_root_rotations
  - unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoverIdentityRootData
  declarations:
    - Langlands.RealCoveringGroups.original_cover_identity_projection
    - Langlands.RealCoveringGroups.normalized_root_rotation_on_original_identity_component
verification: {}
---

# Original normalized rotations on the covered compact identity component

Let $`C:\widetilde G\to G`$ be the original central double cover,
$`\theta`$ the original smooth involution,
$`\widetilde K=C^{-1}(G^\theta)`$, and
$`S=\widetilde K^0`$. Give $`S`$ its original open subgroup Lie
structure.

**Theorem.** The original projection $`S\to G`$ is smooth, has finite
kernel, and its differential image is the full original fixed algebra.
If $`\gamma_\alpha`$ are the original normalized rotations and
$`\delta_\alpha`$ are their same curves regarded in $`S`$, then
$`\delta_\alpha`$ satisfy the original group law and normalization.
Every period of $`\gamma_\alpha`$, in particular $`4\pi`$, remains
a period of $`\delta_\alpha`$.

**Proof.** The original identity component is open, and the differential
of its original inclusion is bijective. Compose it with the original
compact projection. The original fixed-subgroup differential range is
therefore unchanged. The projection kernel embeds in the original finite
covering kernel. Equality of the rotation curves under the original
inclusion preserves their group law, period and projected derivative.
$`\square`$
