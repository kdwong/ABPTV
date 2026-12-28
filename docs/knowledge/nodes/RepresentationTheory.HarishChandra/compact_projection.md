---
id: harish_chandra.compact_projection
title: Projection onto the compact Levi algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_embedding
- harish_chandra.dual_separation
- harish_chandra.compact_compatibility
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactProjection
  declarations:
  - Langlands.HarishChandra.PairEmbedding.compact_projection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Projection onto the compact Levi algebra

**Lemma.** For a [[node:harish_chandra.pair_embedding|closed embedding
of pairs]] $`(i,b)`$ there is a linear map
$`R\colon\mathfrak g\to\mathfrak h`$ such that $`R\kappa_K\thinspace di=1`$ and

$$
   RX=0\space\Longrightarrow\space R[X,\kappa_K\thinspace di(Y)]=0
   \quad(Y\in\mathfrak h).
$$

**Proof.** The image of $`\kappa_K\thinspace di=b\kappa_H`$ is stable under
$`\mathrm{Ad}(i(H))`$. The restriction of the rational adjoint
representation to $`H`$ is rational. By
[[node:harish_chandra.dual_separation|complete reducibility]] take an
equivariant projection onto this image and invert $`\kappa_K\thinspace di`$ on
its image. The kernel of the resulting map $`R`$ is $`H`$-stable.
Thus for $`RX=0`$ and $`\xi\in\mathfrak h^*`$, the function
$`h\mapsto \xi(R\mathrm{Ad}(i(h))X)`$ vanishes identically.
Differentiating at $`1`$ in direction $`Y`$ gives the assertion by
antisymmetry of the bracket. $`\square`$
