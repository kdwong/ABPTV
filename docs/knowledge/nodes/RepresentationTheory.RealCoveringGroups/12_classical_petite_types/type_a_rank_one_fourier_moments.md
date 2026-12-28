---
id: unitary_shimura.type_a_rank_one_fourier_moments
title: The even Fourier coefficients of the real rank-one operator
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_real_sine_moments
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARankOneFourierMoments
  declarations:
  - Langlands.RealCoveringGroups.realSineKernelFourierMoment
  - Langlands.RealCoveringGroups.realSineKernelFourierMoment_recurrence
verification:
  alignment: pending
---

# The even Fourier coefficients of the real rank-one operator

**Definition.** For real $`s>0`$ and $`k\in\mathbb R`$, let

$$
I_k(s)=\int_0^\pi\sin(t)^{s-1}e^{\mathrm{i}kt}\thinspace dt.
$$

**Proposition.** For $`s>0`$ and $`k\in\mathbb R`$ one has

$$
(s+k)I_{k+1}(s)+(s-k)I_{k-1}(s)=0.
$$

For every nonnegative integer $`a`$,

$$
I_{2a}(s)=I_{-2a}(s)
=I_0(s)\prod_{j=0}^{a-1}\frac{2j+1-s}{2j+1+s}.
$$

In particular, either coefficient at weight $`\pm2a`$ is nonzero
exactly when $`s\ne2j+1`$ for $`0\le j<a`$. If $`0<s<1`$, all the normalized
even coefficients $`I_{\pm2a}(s)/I_0(s)`$ are strictly positive.

**Proof.** Put $`H(t)=2\sin(t)^s e^{\mathrm{i}kt}`$. On $`(0,\pi)`$ its
derivative is

$$
\sin(t)^{s-1}\bigl((s+k)e^{\mathrm{i}(k+1)t}+(s-k)e^{\mathrm{i}(k-1)t}\bigr).
$$

Indeed, the product rule gives
$`2\sin(t)^{s-1}e^{\mathrm{i}kt}(s\cos t+\mathrm{i}k\sin t)`$, and
Euler's formula gives the stated expression. The derivative is
integrable by the sine moment theorem. Since $`H`$ is continuous
on $`[0,\pi]`$ and vanishes at both endpoints, integration gives the
recurrence. Substitute $`k=2a+1`$ and $`k=-2a-1`$ and induct on $`a`$.
All denominators and $`I_0(s)`$ are positive. Thus a coefficient
vanishes exactly when one numerator is zero, and every factor is
positive if $`0<s<1`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/type_a_rank_one_fourier_moments.md) includes supplementary proofs for this entry.
