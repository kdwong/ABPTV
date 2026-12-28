---
id: unitary_shimura.rank_one_construction
title: Construction of the direct operator from adjacent operators
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.standard_factorization
- unitary_shimura.parabolic_strings
- unitary_shimura.parabolic_integrals
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RankOneConstruction
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.string_integral
  - Langlands.RealCoveringGroups.StandardIntegral.word_integral
  - Langlands.RealCoveringGroups.StandardIntegral.of_simple
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Construction of the direct operator from adjacent operators

**Theorem.** Consider parabolics $`P_j`$ with common Levi for $`0\le j\le n`$,
with spaces $`V_j`$ and measures $`\mu_{ij}`$ as in the
[[node:unitary_shimura.parabolic_integrals|integral formula]].
Assume the following conditions.

1. For $`0\le j<n`$ an intertwiner $`A_{j+1,j}`$ satisfies the adjacent
integral formula.
2. The scalar integrands from $`0`$ to each $`j`$ are absolutely integrable.
3. The measure $`\mu_{00}`$ is the unit point mass. The product measure
$`\mu_{j,j+1}\otimes\mu_{0j}`$ has image $`\mu_{0,j+1}`$ under
$`(b,a)\mapsto ab`$.

Then the composite $`A_{n,n-1}\cdots A_{1,0}`$ realizes the direct scalar
integral on $`V_0`$ with measure $`\mu_{0n}`$.

**Proof.** Integration against the unit point mass gives the identity
for the empty string. Apply the preceding composition lemma inductively
to the first $`j`$ factors and the next adjacent factor. $`\square`$

**Corollary.** In the
[[node:unitary_shimura.standard_factorization|Weyl group notation]]
assume the adjacent hypothesis only for $`u\to s_i u`$ with $`u^{-1}\alpha_i`$
positive, the measure hypothesis for these steps from $`1`$ through $`u`$,
and absolute convergence of the direct scalar integrals from $`1`$ to each
$`w`$. Then each reduced word for $`w`$ gives a morphism realizing the direct
integral. If the realization of $`V_w`$ is faithful, there exists a unique
such morphism and every reduced expression gives this morphism.

**Proof.** Every suffix of a reduced word is reduced. The next simple
root pulled back by the suffix is positive. The induction in the theorem
therefore applies. Every Weyl group element admits a reduced expression.
Two morphisms realizing the same scalar integrals agree by faithfulness.
$`\square`$
