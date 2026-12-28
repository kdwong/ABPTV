---
id: unitary_shimura.scalar_convergence
title: Scalar convergence from coordinates on the simple root subgroups
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.positive_integrals
- unitary_shimura.rank_one_decay
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.ScalarConvergence
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.rank_one_string
  - Langlands.RealCoveringGroups.Iwasawa.weighted_integrable
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar convergence from coordinates on the simple root subgroups

**Theorem.** In the setting of the
[[node:unitary_shimura.positive_integrals|positive scalar product
formula]], suppose each step measure is the image of the product of
additive Haar measures on real normed spaces $`E_i,F_i`$ of dimensions
$`m_i,k_i`$ by measurable coordinates $`u_i`$. In these coordinates let

$$
 f_i(u_i(x,y))=((1+\Vert x\Vert^2)^2+\Vert y\Vert^2)^{-(m_i+2k_i)/4-t_i/2},
 \qquad t_i>0.
$$

Suppose the change of variable condition of the single step formula
holds with $`F=f_i`$ and $`H=f_{i+1}`$. If the last measure is the
image of a measure on $`N`$ by a measurable inclusion, then the
restriction of $`f_0`$ to $`N`$ is integrable.

**Proof.** In each step the integral at the identity is finite by
[[node:unitary_shimura.rank_one_decay|rank one convergence]]. The
single step change of variable gives absolute convergence at each
translate with the prescribed scalar factor. Apply the positive
product formula and restrict the conclusion at the identity to
$`N`$. $`\square`$

**Lemma.** Let $`W\ge0`$, $`D`$ and $`L`$ be measurable real functions on
$`N`$. Suppose $`e^{D+\delta L}`$ is integrable for every
$`0<\delta\le1`$, and for every $`\delta>0`$ there is a constant
$`C_\delta`$ with $`W\le C_\delta e^{-\delta L}`$. Then
$`We^{D+\epsilon L}`$ is integrable for every $`0<\epsilon\le1`$.

**Proof.** Use the bound for $`\delta=\epsilon/2`$. The resulting
majorant is $`C_{\epsilon/2}e^{D+(\epsilon/2)L}`$. $`\square`$
