---
id: harish_chandra.pair_embedding
title: Closed embeddings of algebraic Harish-Chandra pairs
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairEmbedding
  declarations:
  - Langlands.HarishChandra.PairEmbedding
  - Langlands.HarishChandra.PairEmbedding.injective
  - Langlands.HarishChandra.PairEmbedding.differential_injective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Closed embeddings of algebraic Harish-Chandra pairs

**Definition.** Let $`(\mathfrak l,H)`$ and $`(\mathfrak g,K)`$ be
algebraic Harish-Chandra pairs, with compact Lie algebra maps
$`\kappa_H,\kappa_K`$. A closed embedding consists of a closed embedding
of algebraic groups $`i\colon H\to K`$ and an injective Lie algebra
homomorphism $`b\colon\mathfrak l\to\mathfrak g`$ satisfying

$$
 b(\mathrm{Ad}(h)X)=\mathrm{Ad}(i(h))b(X),
 \qquad b\kappa_H=\kappa_K\thinspace di.
$$

Here the pullback $`i^*\colon\mathbb C[K]\to\mathbb C[H]`$ is
surjective, $`i^*f(h)=f(i(h))`$, and $`di`$ is the Lie map with
$`(di(Y))_1(f)=Y_1(i^*f)`$.

**Lemma.** Both $`i`$ and $`di`$ are injective.

**Proof.** Equality of the images of two points implies equality of
their evaluations on every element of the image of $`i^*`$. Surjectivity
and separation of points give equality in $`H`$. The equation relating
the Lie maps implies injectivity of $`di`$ since $`b\kappa_H`$ is
injective. $`\square`$
