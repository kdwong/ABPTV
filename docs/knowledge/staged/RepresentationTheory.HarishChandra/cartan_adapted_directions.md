---
id: harish_chandra.cartan_adapted_directions
title: Adapted directions for a real Cartan decomposition
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_metric_from_split
- harish_chandra.compact_real_span
- harish_chandra.adapted_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanAdaptedDirections
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.cartan_adapted_directions
---

# Adapted directions for a real Cartan decomposition

**Proposition.** Under the hypotheses of the Cartan metric proposition, let $`H`$ be the specified split element. There are compact infinitesimal directions $`Z_j`$ defining the same compact real group image and real $`\theta`$-negative directions $`X_j`$ satisfying the adapted bracket identities. The action of each element of the complex compact group on the $`Z_j`$ is given by a complex orthogonal matrix. For each $`j`$ there exists $`r_j\geq 0`$ with

$$
 [H,X_j-Z_j]=r_j(X_j-Z_j).
$$

Here $`Z_j`$ stands also for its image in $`\mathfrak g`$.

**Proof.** Take the real compact and noncompact summands in the Cartan decomposition. The bracket of two elements in the same summand is compact, and the bracket of a compact and a noncompact element is noncompact. The metric proposition makes $`\mathrm{ad}\thinspace H`$ self-adjoint and all real compact infinitesimal actions skew-adjoint. Apply the spectral construction of adapted directions. $`\square`$
