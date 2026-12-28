---
id: unitary_shimura.positive_convergence
title: Scalar convergence for a positive parabolic parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.scalar_convergence
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.PositiveConvergence
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.positive_convergence
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar convergence for a positive parabolic parameter

Let $`\lambda`$ be [[node:unitary_shimura.positive_parameter|strictly positive]]
for the parabolic determined by $`J`$. Let a sequence of rank one
subgroups have positive roots $`\gamma_i`$ with coroots outside
$`\mathrm{span}_{\mathbb R}(J^\vee)`$, for $`0\le i<r`$.
Use the product measures and rank one coordinates of
[[node:unitary_shimura.scalar_convergence|scalar convergence]]. Write
$`D_i,L_i`$ for measurable scalar heights on the group. For the root
spaces of dimensions $`p_i,q_i`$ let
$`\Delta=(1+\Vert X\Vert^2)^2+\Vert Y\Vert^2`$. Suppose that on the $`i`$th subgroup

$$
 D_i=-\frac{p_i+2q_i}{4}\log\Delta,\qquad
 L_i=-\frac{\lambda(\gamma_i^\vee)}4\log\Delta .
$$

Suppose further that for each $`x`$ a change of variables $`y\mapsto T(y)`$
on this subgroup takes its Haar measure to $`e^s`$ times itself, and
almost everywhere

$$
 \begin{aligned}
 D_i(yx)&=D_i(T(y))+D_{i+1}(x)-s,\\
 L_i(yx)&=L_i(T(y))+L_{i+1}(x).
 \end{aligned}
$$

Here $`s`$ and $`T`$ may depend on $`x,i`$.

**Proposition.** For every $`\delta>0`$, the function
$`\exp(D_0+\delta L_0)`$ is integrable on the product subgroup with
the indicated measure.

**Proof.** Apply the scalar convergence theorem to $`f_i=\exp(D_i+\delta L_i)`$.
The two height identities give the translation multiplier
$`\exp(D_{i+1}(x)-s+\delta L_{i+1}(x))`$, whose product with the measure
multiplier equals $`f_{i+1}(x)`$. In rank one the extra exponent of
$`\Delta^{-1}`$ is $`\delta\lambda(\gamma_i^\vee)/4>0`$. $`\square`$
