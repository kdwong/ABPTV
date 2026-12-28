---
id: harish_chandra.pair_factor
title: Factorization of closed embeddings of Harish-Chandra pairs
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.group_factor
- harish_chandra.pair_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairFactor
  declarations:
  - Langlands.HarishChandra.PairEmbedding.factor
---

# Factorization of closed embeddings of Harish-Chandra pairs

**Proposition.** Let $`e:M\hookrightarrow P`$ and
$`j:Q\hookrightarrow P`$ be closed embeddings of Harish-Chandra
pairs. Suppose $`\ker j^*\subset\ker e^*`$ on the coordinate
rings and the image of the Lie algebra map of $`e`$ is contained
in that of $`j`$. There exists a closed embedding $`n:M\hookrightarrow Q`$
whose composite with $`j`$ is $`e`$ on both groups and Lie algebras.

**Proof.** Factor the two closed group embeddings and their
differentials. Lift the Lie algebra map through the injective
Lie algebra map of $`j`$. Injectivity gives linearity and the Lie
identity. The compact equivariance and agreement on compact Lie
algebras follow after applying $`j`$. $`\square`$
