---
id: harish_chandra.relative_adapted
title: Adapted directions from simultaneous real weights
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_adapted_directions
- harish_chandra.compact_split_reality
- harish_chandra.regular_split_sign
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeAdapted
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.relative_adapted
---

# Adapted directions from simultaneous real weights

**Theorem.** Let $`D\colon V\to\mathfrak g`$ have abelian image and simultaneous real adjoint weights. Fix $`\delta\in V`$ such that

$$
 \mathfrak g=D(V)+iD(V)+\mathfrak n_{D\delta}+\mathfrak k.
$$

Let $`\theta`$ be a Lie algebra involution fixing $`\mathfrak k`$, negating $`D(V)`$ and having negative eigenspace contained in the derived algebra. Assume that a real structure fixes the real compact directions spanning $`\mathfrak k`$ and all translates of $`D(V)`$ by the compact real group. There are adapted directions $`Z_j,X_j`$ for the same compact real group image, with orthogonal compact action on the indexed directions, $`X_j`$ real and $`\theta`$-negative, and

$$
 [D\delta,X_j-Z_j]=r_j(X_j-Z_j),\qquad r_j\geq0.
$$

**Proof.** The intersection lemma identifies $`\mathfrak k`$ with the fixed algebra. Generation by the compact and split directions proves the two commutation identities for the real structure. The sign on the real noncompact centralizer follows from the simultaneous real weights. Apply the Cartan adapted directions proposition. $`\square`$
