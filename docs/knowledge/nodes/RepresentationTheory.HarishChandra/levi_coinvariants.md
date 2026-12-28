---
id: harish_chandra.levi_coinvariants
title: Restriction to a Levi pair and ordinary coinvariants
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_embedding
- harish_chandra.regular_action
- harish_chandra.compact_compatibility
- harish_chandra.pair_category
- harish_chandra.parabolic_splitting
- harish_chandra.jacquet_generators
- harish_chandra.jacquet_levi
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeviCoinvariants
  declarations:
  - Langlands.HarishChandra.PairEmbedding.restrict
  - Langlands.HarishChandra.Parabolic.Splitting.nilradicalPower
  - Langlands.HarishChandra.Parabolic.Splitting.coinvariants
  - Langlands.HarishChandra.Parabolic.Splitting.coinvariants_group
  - Langlands.HarishChandra.Parabolic.Splitting.coinvariants_lie
  - Langlands.HarishChandra.Parabolic.Splitting.coinvariants_polynomial
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Restriction to a Levi pair and ordinary coinvariants

**Definition.** For a parabolic splitting $`A`$ with Levi embedding
$`e=(b,i)`$ let $`\mathfrak n=j(\ker r)`$. If $`V`$ is a $`(\mathfrak g,K)`$-module,
its ordinary coinvariants are the quotient $`V/\mathfrak nV`$ with
the induced $`(\mathfrak l,H)`$-action. There is no half trace twist
in this convention.

**Proposition.** Restriction to $`(\mathfrak l,H)`$ gives a rational
pair module. Each $`\mathfrak n^k V`$ is a Levi submodule and the
projection to the ordinary coinvariants intertwines both Levi actions.
If the coinvariants are Harish-Chandra, then for every $`H`$-fixed
central $`a\in\mathfrak l`$ there is a nonzero polynomial $`p`$ with
$`p(b(a))V\subset\mathfrak n V`$.

**Proof.** Pull back each regular coefficient along $`i`$ and take its
differential. Compatibility of $`e`$ with the adjoint representations
gives covariance. The compact Levi group and its Levi Lie algebra
preserve $`\mathfrak n`$. Apply
[[node:harish_chandra.jacquet_generators|stability of the filtration]].
The projection identities follow from the quotient action.
The last assertion follows by applying
[[node:harish_chandra.jacquet_levi|algebraicity on coinvariants]]
to this action. $`\square`$
