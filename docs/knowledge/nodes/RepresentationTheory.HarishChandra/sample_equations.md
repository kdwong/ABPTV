---
id: harish_chandra.sample_equations
title: Rescaling the eigenform equations on the reciprocal line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.scalar_samples
- harish_chandra.compact_symbols
- harish_chandra.generic_opposite
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SampleEquations
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.sample_equation
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.symbol_mod_compact
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.sample_levi
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rescaling the eigenform equations on the reciprocal line

**Lemma.** Suppose $`D\subseteq\mathbb C^\times`$ and
$`f_z(\sigma_z(Y)v)=(c+z\eta(Y))f_z(v)`$ for every $`z\in D`$.
With the notation of [[node:harish_chandra.scalar_samples]],

$$
 \phi(L_Yv)+T\phi((D_Y-c)v)=0.
$$

Moreover $`L_X=L_Y`$ if $`X-Y`$ is compact. If $`Y`$ belongs to
the inducing parabolic and $`Z`$ is its Levi component, then
$`\eta(Y)=\eta(Z)`$. If the forms annihilate $`\sigma_z(Y-Z)v`$
and $`\phi(L_Z v)\in T\phi V`$, then $`\phi(L_Y v)\in T\phi V`$.

**Proof.** Subtract $`z\eta(Y)f_z(v)`$ and divide by $`z`$.
The compact differential is independent of the parameter, and
$`\eta`$ vanishes on the compact algebra. The parabolic slope
factors through Levi projection. Apply the first assertion
to $`Y-Z`$ and add the result for $`Z`$ by linearity. $`\square`$
