---
id: unitary_shimura.levi_estimate
title: The weak inequality and the compact Levi integral
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_domination
- unitary_shimura.scalar_convergence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.LeviEstimate
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.polynomial_weight
  - Langlands.RealCoveringGroups.Iwasawa.levi_estimate
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The weak inequality and the compact Levi integral

**Lemma.** Let $`L\le 0`$ and $`W`$ be real functions on a set $`N`$.
Suppose $`W\le A(1-L)^d`$ for some $`A\ge0`$ and integer $`d\ge0`$.
For every $`\delta>0`$ there is a constant $`C_\delta`$ with
$`W\le C_\delta e^{-\delta L}`$.

**Proof.** Apply $`x^d/d!\le e^x`$ to $`x=\delta(1-L)`$ and take
$`C_\delta=A d!\delta^{-d} e^\delta`$. $`\square`$

**Proposition.** Let $`U`$ be a measure space with measure $`du`$,
$`M`$ a group, $`m\colon N\to M`$ and $`J\colon U\times M\to\mathbb R`$.
Suppose $`\Xi`$ on $`M`$ satisfies

$$
 \Xi(b^{-1}a)=\int_U e^{J(u,a)+J(u,b)}\thinspace du .
$$

Let $`u n`$ denote a map $`U\times N\to N`$. Write
$`H=(H_i)`$ for the finite collection of real height functions on $`N`$,
and $`\rho,\nu`$ for real linear forms on the coordinate space. Assume

$$
 \rho H(un)=R(n)+J(u,m(n)),\qquad
 \nu H(un)=L(n),\qquad W(un)=W(n).
$$

If a complex number $`z`$ satisfies the weak inequality

$$
 |z|\le C W(n)e^{R(n)+L(n)+R(n')-L(n')}
       \Xi(m(n')^{-1}m(n)),
$$

then

$$
 |z|\le C\int_U W(un)
 e^{(\rho+\nu)H(un)+(\rho-\nu)H(un')}\thinspace du .
$$

In the application $`U`$ is the compact subgroup of the Levi, $`un`$
denotes conjugation and $`n'=c_t n`$. The identity for $`\Xi`$ is the
compact integral formula for the elementary spherical function at
parameter zero.

**Proof.** Substitute the formula for $`\Xi`$. Move the factors
independent of $`u`$ into the integral. Addition of the two height
identities for $`\rho`$ and subtraction of those for $`\nu`$ give the
displayed exponent. $`\square`$
