---
id: harish_chandra.adapted_actions
title: The adapted Lie brackets on compact submodules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_form
- harish_chandra.compact_differentiation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.AdaptedActions
  declarations:
  - Langlands.HarishChandra.Casimir.bracket_action
  - Langlands.HarishChandra.Casimir.IsAdapted.compact_action
  - Langlands.HarishChandra.Casimir.IsAdapted.mixed_action
  - Langlands.HarishChandra.Casimir.IsAdapted.grading_action
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The adapted Lie brackets on compact submodules

**Lemma.** If $`[Z,X]=\sum_k a_k X_k`$ with $`a_k\in\mathbb R`$ and $`\sigma`$ is a complex Lie action, then

$$
 \sigma(Z)\sigma(X)v-\sigma(X)\sigma(Z)v
    =\sum_k a_k\sigma(X_k)v .
$$

**Proposition.** Suppose the directions are adapted. Let $`W,U`$ embed as real vector spaces in the pair module $`V`$ and suppose $`Y_i,T_i`$ on $`W,U`$ are the restrictions of the compact generators $`Z_i`$ and $`P_j:W\to U`$ is the restriction of $`X_j`$. Then

$$
 [Y_i,Y_j]=\sum_k d_{ijk}Y_k,\qquad
 T_iP_j=P_jY_i+\sum_k a_{ijk}P_k.
$$

The condition on the distinguished index holds for $`Y_i`$ and $`P_i`$ as in the least eigenvalue theorem.

**Proof.** Apply the embeddings, the intertwining hypotheses and the first identity, which follows from preservation of brackets and linearity. Both embeddings are injective. A zero generator acts by zero. $`\square`$
