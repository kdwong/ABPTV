---
id: unitary_shimura.type_a_real_sine_moments
title: Real sine moments for the type A rank-one operator
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeARealRankOneSineMoments
  declarations:
  - Langlands.RealCoveringGroups.intervalIntegrable_typeASineMoment
  - Langlands.RealCoveringGroups.intervalIntegrable_realSineKernel
  - Langlands.RealCoveringGroups.typeASineMoment_pos
  - Langlands.RealCoveringGroups.realSineKernel_cartan_integral
  - Langlands.RealCoveringGroups.realSineKernel_root_integral
verification:
  alignment: pending
---

# Real sine moments for the type A rank-one operator

**Proposition.** For $`s>-1`$, the function $`t\mapsto\sin(t)^s`$ is integrable on $`[0,\pi]`$. Its integral $`J(s)=\int_0^\pi\sin(t)^s\thinspace dt`$ is strictly positive. For $`\nu>0`$ one has

$$
(\nu+1)J(\nu+1)=\nu J(\nu-1),
\qquad
\int_0^\pi\sin(t)^{\nu-1}\cos(2t)\thinspace dt
=\frac{1-\nu}{1+\nu}J(\nu-1).
$$

**Proof.** For $`s\geq0`$ the integrand is continuous. For $`-1<s<0`$ the inequality $`\sin t\geq 2t/\pi`$ on $`(0,\pi/2]`$ bounds the integrand above by $`(2t/\pi)^s`$, which is integrable. Reflection about $`\pi/2`$ proves integrability on the second half. Positivity on the open interval implies $`J(s)>0`$. The function $`\sin(t)^\nu\cos t`$ is continuous on the closed interval, vanishes at both endpoints, and on the open interval has derivative $`\nu\sin(t)^{\nu-1}-(\nu+1)\sin(t)^{\nu+1}`$. Integrating the derivative gives the recurrence. Substitution of $`\cos(2t)=1-2\sin^2t`$ gives the second formula. $`\square`$

**Corollary.** For $`\nu>0`$ and $`k\in\lbrace-2,2\rbrace`$ the integral of $`\sin(t)^{\nu-1}e^{ikt}`$ over $`[0,\pi]`$ is $`(1-\nu)J(\nu-1)/(1+\nu)`$.

**Proof.** Its real part is the cosine moment. Its imaginary part vanishes because its integrand changes sign under $`t\mapsto\pi-t`$. $`\square`$

**Corollary.** Let $`F(t)=a+b e^{2\mathrm{i}t}+c e^{-2\mathrm{i}t}`$
for $`a,b,c\in\mathbb C`$. For $`\nu>0`$,

$$
\frac{1}{J(\nu-1)}\int_0^\pi\sin(t)^{\nu-1}F(t)\thinspace dt
=\frac{F(0)+\nu F(\pi/2)}{1+\nu}.
$$

The expression on the right is continuous for $`\nu\geq0`$ and
equals $`F(0)`$ at zero.

**Proof.** By the preceding coefficient formulas, the normalized
integral is $`a+(1-\nu)(b+c)/(1+\nu)`$. Since $`F(0)=a+b+c`$ and
$`F(\pi/2)=a-b-c`$, this is the claimed expression. $`\square`$

**Corollary.** Suppose a complex representation is a sum of the three
rotation weight spaces of weights $`0,2,-2`$. For $`\nu>0`$ and
$`\nu\ne1`$, convolution with the real sine kernel on $`[0,\pi]`$ is
bijective on the representation.

**Proof.** The coefficients on the zero-weight space and the sum of
the other two spaces are $`J(\nu-1)`$ and $`(1-\nu)J(\nu-1)/(1+\nu)`$.
Both are nonzero. Rotation through $`\pi/2`$ acts by $`1`$ on the
first space and $`-1`$ on the second, so their sum is direct.
Multiplication by the reciprocal scalars gives the inverse. $`\square`$

**Proposition.** Let $`\nu>0`$ and let $`F:\mathbb R\to\mathbb C`$ be continuously differentiable. Set $`w(t)=\sin(t)^{\nu-1}`$ on $`[0,\pi]`$. Then

$$
\begin{aligned}
\int_0^\pi w(t)\bigl((\nu+1)\cos(2t)F(t)+\sin(2t)F'(t)\bigr)\thinspace dt
  &=-(\nu-1)\int_0^\pi w(t)F(t)\thinspace dt,\\
\int_0^\pi w(t)\left(\tfrac{\nu+1}{2}\sin(2t)F(t)+\sin^2(t)F'(t)\right)\thinspace dt
  &=0.
\end{aligned}
$$

**Proof.** Differentiate $`2\sin(t)^\nu\cos(t)F(t)`$ and $`\sin(t)^{\nu+1}F(t)`$ on $`(0,\pi)`$. In the first case the derivative is the integrand on the left plus $`(\nu-1)w(t)F(t)`$. In the second case it is the stated integrand. In both cases the primitive is continuous on $`[0,\pi]`$ and vanishes at the endpoints. The derivatives are integrable because $`w`$ is integrable and the other factors are continuous on the closed interval. The fundamental theorem of calculus yields both identities. $`\square`$

The earlier Lean edition contains supporting arguments in [`TypeARankOneLevelTwoKernel.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeARankOneLevelTwoKernel.lean#L193).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/type_a_real_sine_moments.md) includes supplementary proofs for this entry.
