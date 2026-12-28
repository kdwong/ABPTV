---
id: unitary_shimura.analytic_along
title: Holomorphic extension of scalar compact sections along a split direction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.analytic_coefficients
- unitary_shimura.analytic_compact_integral
- unitary_shimura.compact_haar
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.AnalyticAlong
  declarations:
  - Langlands.RealCoveringGroups.AnalyticAlong
  - Langlands.RealCoveringGroups.AnalyticAlong.continuous
  - Langlands.RealCoveringGroups.AnalyticAlong.of_integral
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Holomorphic extension of scalar compact sections along a split direction

**Definition.** Let $`D\in\mathrm{End}(V)`$ and $`R`$ be a compact
space. A family $`b_v(t,k)`$ of complex functions on $`\mathbb R\times R`$
is *analytic along $`D`$* if, for every $`v`$ and $`t`$, there is a disc
about $`t`$ on which $`b_v`$ has a holomorphic extension in the first
variable, with derivative extending $`b_{Dv}`$. More precisely take
the hypotheses on $`F,G`$ of the
[[node:unitary_shimura.analytic_compact_integral|compact integral
lemma]] for $`b=b_v`$ and $`b_1=b_{Dv}`$. In particular $`b_v(t,\cdot)`$
is continuous by restriction at the centre of the disc.

**Proposition.** Suppose $`dk`$ is a finite measure on $`R`$ and
$`C(v,w;t,k)`$ is bilinear in $`v,w`$. Suppose that for each $`w`$ the
family is analytic along $`D`$ and
$`\int_R C(v,w;0,k)\thinspace dk=B(v,w)`$, where $`B`$ is bilinear. There is
an [[node:unitary_shimura.analytic_coefficients|analytic coefficient]]
$`m`$ for $`D`$ and $`B`$ given by

$$
                 m(v,w;t)=\int_R C(v,w;t,k)\thinspace dk .
$$

**Proof.** Each integrand is continuous on the compact space, hence
integrable. Bilinearity passes to the integral. The compact integral
lemma gives analyticity and the prescribed derivative at every real
point. The initial identity is the stated one. $`\square`$
