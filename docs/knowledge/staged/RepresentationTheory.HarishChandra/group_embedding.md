---
id: harish_chandra.group_embedding
title: A closed embedding of complex affine groups
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.group_differential
- harish_chandra.pair_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupEmbedding
  declarations:
  - Langlands.HarishChandra.GroupEmbedding
  - Langlands.HarishChandra.GroupEmbedding.di
  - Langlands.HarishChandra.PairEmbedding.toGroup
---

# A closed embedding of complex affine groups

**Definition.** A closed embedding $`j:H\hookrightarrow G`$ of
complex affine groups is a homomorphism equipped with a surjective
homomorphism of coordinate algebras $`j^*:\mathbb C[G]\to \mathbb C[H]`$ such that $`j^*f(x)=f(jx)`$ for every $`x,f`$. Its
differential is the unique Lie homomorphism obtained by
differentiating this equation at the identity. Forgetting the
ambient Lie algebras in a closed embedding of pairs gives a
closed embedding of the compact algebraic groups.
