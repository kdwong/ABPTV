---
id: harish_chandra.normalized_stages
title: Induction in stages for the algebraic right adjoints
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induction_stages
- harish_chandra.compact_values
- harish_chandra.compact_compatibility
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedStages
  declarations:
  - Langlands.HarishChandra.Parabolic.normalized_stages
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Induction in stages for the algebraic right adjoints

**Theorem.** Use the parabolics $`P\subset Q`$, $`B\subset L`$ and characters
$`\mu,\eta,\nu`$ of [[node:harish_chandra.induction_stages|normalized
induction in stages]], with $`\eta`$ the outer character. Let $`E`$ be
any algebraic $`(\mathfrak m,C)`$-module. Suppose $`\mathfrak g=\mathfrak p+ \mathfrak k`$, the radical sequence and the characters satisfy the
hypotheses of that theorem, and the parabolics $`Q`$ and $`B`$ satisfy
the algebraic inclusion, decomposition, intersection and covariance
conditions of [[node:harish_chandra.compact_values|compact realization]].
Then evaluation twice gives an isomorphism

$$
 I_Q^G(I_B^L(E,\nu),\eta)\xrightarrow{\thickspace\sim\thickspace}I_P^G(E,\mu).
$$

More precisely, the value at the identity after applying this
isomorphism is the value at the identity in $`L`$ of the value at
the identity in $`G`$.

**Proof.** The two algebraic right adjoints are pair modules.
Their evaluations are equivariant for the compact Levi subgroup
and satisfy the respective infinitesimal covariance identities.
The compact realization theorem supplies all regular sections and
separation. Restriction of scalars along the
[[node:harish_chandra.compact_compatibility|algebraic inclusion]]
preserves regular functions. Apply induction in stages to the
two evaluations and identify the resulting simultaneous action
with the action of the iterated induction. $`\square`$
