---
id: affine_group_schemes.smooth_reduced_over_field
title: Reducedness of smooth affine schemes over fields
kind: theorem
status: proved
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.SmoothReducedOverField
  declarations:
  - Langlands.AlgebraicGeometry.isReduced_of_affine_smooth_over_field
verification:
  alignment: pending
---

# Reducedness of smooth affine schemes over fields

**Proposition.** A smooth affine scheme over a field is reduced.

**Proof.** The standard smooth affine opens admit étale morphisms to affine space. On such an open, let $`A`$ be the polynomial coordinate ring of the affine space and $`B`$ the coordinate ring of the open. Flatness embeds $`B`$ into its generic fiber $`B\otimes_A\mathrm{Frac}(A)`$. This fiber is reduced because it is étale over a field. Thus $`B`$ is reduced, and the opens cover the scheme. $`\square`$
