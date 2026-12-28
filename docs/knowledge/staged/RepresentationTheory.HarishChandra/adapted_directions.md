---
id: harish_chandra.adapted_directions
title: Adapted directions from a Cartan inner product
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.paired_directions
- harish_chandra.paired_coefficients
- harish_chandra.regular_frame_action
- harish_chandra.lift_compact_basis
- harish_chandra.adapted_scaling
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.AdaptedDirections
  declarations:
  - Langlands.HarishChandra.Casimir.adapted_directions
---

# Adapted directions from a Cartan inner product

**Theorem.** In a Harish-Chandra pair $`(\mathfrak g,K)`$ let $`K_0`$ be a compact real form and let $`U`$ be the real span of the given compact Lie directions in $`\mathfrak g`$. Let $`W\subset\mathfrak g`$ be a real subspace and $`H\in W`$. Assume $`[U,U]\subset U`$, $`[U,W]\subset W`$, $`[H,W]\subset U`$, and $`K_0`$ preserves $`U`$. Equip the underlying real vector space of $`\mathfrak g`$ with a positive inner product for which the following conditions hold.

* $`\mathrm{ad}H`$ is self-adjoint.
* $`K_0`$ acts by isometries on $`U`$.
* Every $`\mathrm{ad}Z`$ with $`Z\in U`$ acts by a skew-adjoint operator on $`W`$.

There exist compact directions defining the same compact real group, and noncompact directions in $`W`$, adapted in the sense of Definition 34.1. The compact directions transform orthogonally under the full algebraic compact group. Each difference of a noncompact direction and its corresponding compact direction has a nonnegative real weight for $`H`$, allowing the zero vector.

**Proof.** Apply the paired directions lemma to $`D=\mathrm{ad}H`$. The hypotheses imply $`DU\subset W`$ by skew symmetry of the bracket. Write $`Z_i,X_i`$ for the resulting families. Expand the compact brackets in the first family. For the mixed brackets use the coefficient lemma with $`A_i=\mathrm{ad}Z_i`$. The normalized vector in the direction of $`H`$ has the required bracket with each $`Z_i`$. The coefficient lemma supplies a common positive scalar. Lift the compact directions and rescale both families by this scalar. The rescaling lemma proves the bracket identities and the weight assertion. The change of compact directions preserves the real group, and regular continuation of the compact matrices gives orthogonality on $`K`$. $`\square`$
