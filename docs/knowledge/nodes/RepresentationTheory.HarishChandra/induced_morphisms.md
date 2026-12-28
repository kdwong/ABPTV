---
id: harish_chandra.induced_morphisms
title: Morphisms and left exactness of algebraic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_induction
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedMorphisms
  declarations:
  - Langlands.HarishChandra.PairInduction.evaluation_map
  - Langlands.HarishChandra.PairInduction.map
  - Langlands.HarishChandra.PairInduction.map_value
  - Langlands.HarishChandra.PairInduction.map_id
  - Langlands.HarishChandra.PairInduction.map_comp
  - Langlands.HarishChandra.PairInduction.map_injective
  - Langlands.HarishChandra.PairInduction.map_exact
  - Langlands.HarishChandra.Parabolic.twistHom
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Morphisms and left exactness of algebraic induction

**Definition.** Fix a Harish-Chandra pair and a homomorphism $`j`$ into
the monoid of words on its two actions, as in
[[node:harish_chandra.pair_induction|algebraic induction]]. Denote
induction by $`I`$. For each morphism $`f\colon E\to F`$ of inducing data,
$`I(f)`$ is the Frobenius lift of $`f`$ composed with evaluation on $`I(E)`$.
In [[node:harish_chandra.normalized_induction|normalized induction]],
the morphism of the two inflated, twisted representations attached to
a Levi morphism $`f`$ is the same linear map. Indeed the additional
character acts by the same scalar on either side.

**Theorem.** For all words $`d`$ and $`v\in I(E)`$ one has
$`I(f)v(d)=f(v(d))`$. Induction is linear on morphisms and preserves
identities, compositions, injectivity, and left exact sequences.

**Proof.** Evaluating after translation by $`d`$ gives the displayed
equality. This implies linearity, preservation of identities and
composition, and the assertion about injections. Suppose that
$`0\to E\xrightarrow{f}F\xrightarrow{g}W`$ is exact.
Let $`S=\ker I(g)`$. The restriction of evaluation to $`S`$ has image in
$`\ker g=f(E)`$. Its unique factorization through $`f`$ is equivariant
since $`f`$ is injective. Lift this factorization by Frobenius reciprocity.
Its composition with $`I(f)`$ is the inclusion of $`S`$ by uniqueness of
the Frobenius lift. Conversely $`I(g)I(f)=0`$. $`\square`$
