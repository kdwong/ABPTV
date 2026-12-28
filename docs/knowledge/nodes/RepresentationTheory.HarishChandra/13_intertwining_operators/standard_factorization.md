---
id: unitary_shimura.standard_factorization
title: Factorization of standard operators along reduced expressions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.parabolic_integrals
- unitary_shimura.spherical_fpp
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardFactorization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.inversion_subset_of_length_additive
  - Langlands.RealCoveringGroups.StandardIntegral.word
  - Langlands.RealCoveringGroups.StandardIntegral.length_additive
  - Langlands.RealCoveringGroups.StandardIntegral.reduced
  - Langlands.RealCoveringGroups.StandardIntegral.independent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Factorization of standard operators along reduced expressions

**Definition.** Let $`W`$ be a Weyl group with positive roots $`R^+`$
and simple reflections $`s_i`$. Put $`\mathcal I(w)=R^+\cap w^{-1}(-R^+)`$.
For a fixed inducing datum $`(\sigma,\nu)`$, let $`V_w`$ be the module
at the transformed datum $`(w\sigma,w\nu)`$. Write
$`A_{v,u}:V_u\to V_v`$ for the standard operator attached to
$`vu^{-1}`$ at $`(u\sigma,u\nu)`$. Use compatible transports back to
the original Levi, so that the common-Levi parabolic for $`w`$ is
$`w^{-1}Pw`$. We write $`A_{v,u}`$ only on intervals
$`\mathcal I(u)\subseteq\mathcal I(v)`$.

**Theorem.** Suppose that on those intervals the operators satisfy
the coefficient integral formulas of
[[node:unitary_shimura.parabolic_integrals|the composition theorem]],
with faithful realizations. Assume the identity measure is the point mass
at the identity and the measure for $`1\to v`$ is the image of the
product for $`1\to u\to v`$ whenever
$`\mathcal I(u)\subseteq\mathcal I(v)`$.
Then for $`\ell(wu)=\ell(w)+\ell(u)`$ one has

$$
 A_{wu,1}=A_{wu,u} A_{u,1}.
$$

For every reduced decomposition $`w=s_{i_r}\cdots s_{i_1}`$, put
$`w_j=s_{i_j}\cdots s_{i_1}`$, $`w_0=1`$. Then

$$
 A_{w,1}=A_{w_r,w_{r-1}}\cdots A_{w_1,1}.
$$

The product is independent of the reduced decomposition.

**Proof.** Appending a simple reflection on the left of a reduced
word without cancellation preserves every previous inversion. In fact
the new reflection reverses only its own positive root, and the inverse
image of that root under the shorter word is positive. Applying this
observation successively to reduced words for $`u`$ and $`w`$ gives
$`\mathcal I(u)\subseteq\mathcal I(wu)`$. The two-factor assertion follows
from the composition theorem. Apply the same argument successively to
the suffixes of the given word. The empty product is the identity by
the point mass formula. Both products for two reduced words are the
same standard operator. $`\square`$

For a general Levi the chambers of the restricted hyperplane arrangement
need not be indexed simply transitively by a Weyl group. The common-Levi
composition assertion uses the parabolics themselves. No choice of a
multiplicative section of a normalizer is implicit.
