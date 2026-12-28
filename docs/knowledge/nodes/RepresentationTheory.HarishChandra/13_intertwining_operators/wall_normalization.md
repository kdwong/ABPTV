---
id: unitary_shimura.wall_normalization
title: Normalization by the separating hyperplanes
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_factorization
- unitary_shimura.standard_factorization
- unitary_shimura.parabolic_strings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.WallNormalization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.wallFactor
  - Langlands.RealCoveringGroups.StandardIntegral.wallFactor_mul
  - Langlands.RealCoveringGroups.StandardIntegral.normalized_string
  - Langlands.RealCoveringGroups.StandardIntegral.normalized_reflections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalization by the separating hyperplanes

**Definition.** Fix a scalar $`c_\alpha`$ for every wall $`\alpha`$.
For a pair of separating sets $`U\subset V`$ define

$$
 c(V|U)=\prod_{\alpha\in V\setminus U}c_\alpha.
$$

For a chain $`U\subset V\subset W`$ one has
$`c(W|U)=c(W|V)c(V|U)`$, since the two differences form a disjoint
partition. In particular $`c(U|U)=1`$.

**Proposition.** Let $`P_0,\ldots,P_n`$ be a minimal string of
parabolics and $`S_i`$ their separating sets relative to $`P_0`$.
Suppose the standard operators $`A_{Q|P}`$ satisfy the unnormalized
factorization along increasing intervals and $`A_{P_0|P_0}=1`$.
On such intervals put
$`R_{Q|P}=c(S_Q|S_P)A_{Q|P}`$. Then

$$
 R_{P_n|P_0}=R_{P_n|P_{n-1}}\cdots R_{P_1|P_0}.
$$

**Proof.** Minimality implies $`S_i\subset S_{i+1}`$ by
[[node:unitary_shimura.parabolic_strings|the wall count]]. Multiply
the factorization for each successive interval by the corresponding
product of scalars and induct on the length. $`\square`$

**Theorem.** In the setting of
[[node:unitary_shimura.standard_factorization|Weyl factorization]],
take $`S_w`$ to be the inversion set of $`w`$. Assume the integral formulas
on increasing intervals, the product formula for the measures, point
mass at the identity and separation by the section evaluations. If
adjacent normalized operators in opposite directions are mutually
inverse, then the normalized operator for any word is the ordered
product of the normalized operators for its letters.

**Proof.** The scalar chain rule gives the increasing interval
normalization. Apply [[node:unitary_shimura.normalized_factorization|adjacent
cancellation]]. $`\square`$

All assertions at a fixed parameter require the indicated factors to
be defined there. In particular the inverse hypothesis does not follow
from the increasing interval formula alone.
