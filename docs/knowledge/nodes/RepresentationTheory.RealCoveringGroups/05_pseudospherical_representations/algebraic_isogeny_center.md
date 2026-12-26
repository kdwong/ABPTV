---
id: unitary_shimura.algebraic_isogeny_center
title: The complex centers of a real étale isogeny
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- reductive_groups.etale_isogeny_center
- affine_group_schemes.smooth_reduced_over_field
- unitary_shimura.root_endpoint_and_weyl_comparisons
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicIsogenyCenter
  declarations:
  - Langlands.RealCoveringGroups.isIso_of_etale_of_card_complexCenter_le
  - Langlands.RealCoveringGroups.isIso_of_etale_of_card_complexCenter_le_of_finite
  - Langlands.RealCoveringGroups.realPointMulHomeomorphOfSchemeIso
  - Langlands.RealCoveringGroups.complexPoint_map_mem_center
verification:
  alignment: pending
---

# The complex centers of a real étale isogeny

**Proposition.** Let $`f\colon G\to H`$ be a surjective étale homomorphism of affine real algebraic groups, with $`G`$ smooth and geometrically connected. If $`Z(G(\mathbb C))`$ is finite of order at most $`|Z(H(\mathbb C))|`$, then $`f`$ is an isomorphism. An isomorphism of affine real group schemes induces an isomorphism of topological groups on real points. For every smooth affine real algebraic group $`G`$ and every commutative $`\mathbb C`$-algebra $`B`$, the image in $`G(B)`$ of any element of $`Z(G(\mathbb C))`$ is central.

**Proof.** The complexification of $`G`$ is smooth, hence reduced. Base change preserves surjectivity and étaleness. The comparison on field points identifies the two centers with the centers of the complexifications on complex points. The center criterion over $`\mathbb C`$ applies, and the resulting isomorphism descends along $`\mathrm{Spec}\mathbb C\to\mathrm{Spec}\mathbb R`$. The maps on real points induced by an isomorphism and its inverse are continuous. The assertion over $`B`$ follows by applying the centrality criterion on test schemes to the complexification and $`\mathrm{Spec}\thinspace B`$. $`\square`$

The comparison of orders may use finiteness of the target center, since
the surjection of centers over $`\mathbb C`$ gives this finiteness.
