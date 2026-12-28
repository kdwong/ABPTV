---
id: unitary_shimura.rank_one_decay
title: Absolute convergence of the scalar rank one integral
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_domination
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.RankOneDecay
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.rank_one_integrable
  - Langlands.RealCoveringGroups.Iwasawa.rank_one_parameter
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Absolute convergence of the scalar rank one integral

**Proposition.** Let $`E,F`$ be real normed vector spaces of finite
dimensions $`m,k`$ with additive Haar measures. If $`4s>m+2k`$, then

$$
 (x,y)\longmapsto \big((1+\Vert x\Vert^2)^2+\Vert y\Vert^2\big)^{-s}
$$

is integrable on $`E\times F`$.

**Proof.** Choose $`a>m`$ and $`b>k`$ with $`a/4+b/2=s`$. The quantity
in parentheses dominates both $`(1+\Vert x\Vert^2)^2`$ and $`1+\Vert y\Vert^2`$.
Consequently the integrand is bounded above by
$`(1+\Vert x\Vert^2)^{-a/2}(1+\Vert y\Vert^2)^{-b/2}`$. Each factor is integrable
on the corresponding space by the radial integral criterion. Fubini's
theorem proves the claim. $`\square`$

**Corollary.** For $`s=(m+2k)/4+t/2`$ the conclusion holds for every
$`t>0`$. In rank one these are the exponents of the scalar section
in coordinates scaled so that its denominator has the displayed
form, with $`m=\dim\mathfrak g_\alpha`$ and
$`k=\dim\mathfrak g_{2\alpha}`$. The case $`k=0`$ is included.

**Proof.** The hypothesis is equivalent to $`2t>0`$. $`\square`$

This verifies the numerical integral used for
[[node:unitary_shimura.tempered_domination|scalar domination]].
Identification of the Iwasawa coordinates of each real rank one
subgroup is a separate Lie theoretic assertion.
