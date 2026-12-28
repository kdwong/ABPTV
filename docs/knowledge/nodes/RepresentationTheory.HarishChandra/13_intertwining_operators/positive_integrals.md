---
id: unitary_shimura.positive_integrals
title: Convergence of a scalar integral by positive rank one factors
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_decay
- unitary_shimura.parabolic_integrals
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.PositiveIntegrals
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.positive_step
  - Langlands.RealCoveringGroups.Iwasawa.positive_comp
  - Langlands.RealCoveringGroups.Iwasawa.positive_string
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Convergence of a scalar integral by positive rank one factors

**Lemma.** Let $`G`$ be a measurable group and let $`\mu`$ be a measure
on $`G`$. Let $`F`$ be a measurable integrable real function on $`G`$.
Suppose for each $`x\in G`$ a change of variable $`T_x`$ and constants
$`b_x,d_x`$, with $`0\le d_x<\infty`$, satisfy

$$
 (T_x)_*\mu=d_x\mu,\quad F(yx)=b_x F(T_x y)
 \space\text{almost everywhere},\quad H(x)=b_xd_x .
$$

Then the integral of $`F(yx)`$ converges absolutely and equals
$`H(x)\int F\thinspace d\mu`$.

**Proof.** Both assertions follow by the change of variable and the
identity for the image measure. $`\square`$

**Theorem.** Let $`f_i`$ be measurable real functions on $`G`$, with
$`f_0\ge0`$. Suppose $`\mu_0`$ is the mass at $`1`$ and $`\mu_{i+1}`$ is
the image of $`\beta_i\times\mu_i`$ by $`(y,z)\mapsto zy`$, with
all measures countable sums of finite measures. If for all $`i<n`$
and $`x\in G`$ the step integrals converge absolutely with

$$
 \int f_i(yx)\thinspace d\beta_i(y)=c_i f_{i+1}(x),
$$

then the direct integral converges absolutely and

$$
 \int f_0(yx)\thinspace d\mu_n(y)=\left(\prod_{i<n}c_i\right)f_n(x).
$$

**Proof.** Induct on $`n`$. The assertion for $`n=0`$ is evaluation at
the identity. In the product integral the inner integrand
$`f_0(zyx)`$ is nonnegative. Its integral in absolute value is therefore
its integral, which by induction is a constant times $`f_i(yx)`$. This
is integrable by the step hypothesis. Fubini's theorem gives both
convergence and the asserted value for $`i+1`$. $`\square`$

In applications the [[node:unitary_shimura.rank_one_decay|rank one
integral]] and the first lemma give each step. The positivity here
concerns only the scalar majorant. There is no positivity condition
on the inducing module in the
[[node:unitary_shimura.parabolic_integrals|operator product formula]].
