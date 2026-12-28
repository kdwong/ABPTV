---
id: harish_chandra.induction_change
title: Transport of algebraic induction by an isomorphism of pairs
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.restriction_joint
- harish_chandra.pair_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionChange
  declarations:
  - Langlands.HarishChandra.PairInduction.change_lift
  - Langlands.HarishChandra.PairInduction.change_equiv
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transport of algebraic induction by an isomorphism of pairs

Let $`c`$ be an isomorphism between two Harish-Chandra pairs, and
$`j,j'`$ the maps on generators of two inducing subpairs. Suppose
$`c_*j'=je`$ for an isomorphism $`e`$ on the inducing actions.
Let $`a:E\to E'`$ be a linear isomorphism intertwining the action
on $`E`$ restricted by $`e`$ and the action on $`E'`$. Write $`I,I'`$
for the respective algebraic inductions.

**Theorem.** There is a unique intertwiner $`T:I^c\to I'`$ satisfying

$$
 \mathrm{ev}'(wTx)=a\mathrm{ev}(c_*(w)x)
 \qquad (x\in I,\space w\text{ any word}).
$$

It is an isomorphism. The existence and uniqueness assertion uses
only a morphism of the inducing modules and a restriction of pairs.

**Proof.** Restriction by $`c`$ satisfies the relations of the
corresponding pair. The compatibility on generators makes
$`a\mathrm{ev}`$ a morphism on the inducing subpair.
[[node:harish_chandra.pair_induction|Frobenius reciprocity]] gives
the unique lift. Equivariance gives the displayed equation for every
word. Apply the same construction to the inverse data. Evaluation
on every translate shows both composites equal the identity. $`\square`$
