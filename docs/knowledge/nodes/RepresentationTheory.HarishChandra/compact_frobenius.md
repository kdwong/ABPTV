---
id: harish_chandra.compact_frobenius
title: Frobenius reciprocity in a fixed compact realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_realization
- harish_chandra.normalized_induction
- harish_chandra.pair_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactFrobenius
  declarations:
  - Langlands.HarishChandra.Parabolic.equivalence_of_compact
  - Langlands.HarishChandra.Parabolic.compact_frobenius
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Frobenius reciprocity in a fixed compact realization

**Proposition.** Suppose $`\mathfrak g=\mathfrak p+\mathfrak k`$. Let $`W`$ be an algebraic pair module with a compact Levi morphism $`q:W\to E`$ infinitesimally equivariant for the normalized inducing action on $`E`$. Suppose the compact translates of $`q`$ separate points and give every regular compact section. The morphism from $`W`$ to the normalized induction induced by $`q`$ is an isomorphism intertwining the two evaluations. Let $`V`$ be any algebraic pair module. Every compact Levi morphism $`a:V\to E`$ with the same infinitesimal equivariance has a unique lift $`T:V\to W`$ commuting with both ambient actions and satisfying $`qT=a`$.

**Proof.** The two equivariances give parabolic morphisms. By [[node:harish_chandra.pair_induction|reciprocity for algebraic induction]], $`q`$ and $`a`$ lift to maps into normalized induction. The first lift is bijective by [[node:harish_chandra.compact_realization|compact restriction]]. Composing the second lift with its inverse gives $`T`$. The equations on every compact translate of a vector give uniqueness by separation. $`\square`$
