---
id: unitary_shimura.analytic_coefficients
title: Infinitesimal determination of matrix coefficients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.open_cell_limit
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.AnalyticCoefficients
  declarations:
  - Langlands.RealCoveringGroups.IsAnalyticCoefficient
  - Langlands.RealCoveringGroups.IsAnalyticCoefficient.vanish
  - Langlands.RealCoveringGroups.IsAnalyticCoefficient.commute
  - Langlands.RealCoveringGroups.IsAnalyticCoefficient.limit_commute
  - Langlands.RealCoveringGroups.IsAnalyticCoefficient.limit_negative
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal determination of matrix coefficients

**Definition.** Let $`V,F`$ be complex vector spaces with a bilinear pairing
$`b(v,f)`$ and let $`A\in\mathrm{End}_{\mathbb C}V`$.
An analytic coefficient for $`A`$ and $`b`$ is a bilinear family of real
analytic functions $`m_{v,f}\colon\mathbb R\to\mathbb C`$ satisfying

$$
 m_{v,f}(0)=b(v,f),\qquad m_{v,f}'(t)=m_{Av,f}(t).
$$

For an induced representation we take $`A=d\pi(H)`$ and
$`m_{v,f}(t)=\langle\pi(\exp(tH))v,f\rangle`$.

**Lemma.** If $`b(A^nv,f)=0`$ for every $`n\geq 0`$, then $`m_{v,f}=0`$.
Let $`Y`$ be an endomorphism of $`V`$, let $`r\in\mathbb R`$, and suppose
$`AY-YA=rY`$ and $`b(Yx,f)=b(x,f')`$ for every $`x\in V`$. Then

$$
 m_{Yv,f}(t)=e^{rt}m_{v,f'}(t).
$$

**Proof.** The $`n`$th derivative at zero is $`b(A^nv,f)`$. Analytic
uniqueness proves the first assertion. For the second, let $`z_v`$ be the
difference of the displayed functions. Then $`z_v(0)=0`$ and, by the
product rule, $`z_v'=z_{(A+r)v}`$. Thus every derivative of $`z_v`$ at zero
vanishes. The identity theorem gives $`z_v=0`$ on $`\mathbb R`$. $`\square`$

**Corollary.** Suppose $`s(t)m_{v,f}(t)`$ has limit $`L(v,f)`$ as
$`t\to+\infty`$ for all $`v,f`$. Under the hypotheses of the lemma,
$`L(Yv,f)=L(v,f')`$ if $`r=0`$, and $`L(Yv,f)=0`$ if $`r<0`$.

**Proof.** Multiply the identity by $`s(t)`$, take limits, and apply
$`e^{rt}\to 0`$ for $`r<0`$. $`\square`$
