---
id: unitary_shimura.tempered_domination
title: Uniform domination of the open cell pairing
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.iwasawa_bounds
- unitary_shimura.section_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedDomination
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.integrable_average
  - Langlands.RealCoveringGroups.Iwasawa.tempered_domination
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform domination of the open cell pairing

**Lemma.** Let $`U`$ be a finite measure space, $`N`$ a space with a
$`\sigma`$-finite measure, and $`(u,n)\mapsto u\cdot n`$ a measurable
family of measure preserving transformations of $`N`$. If $`D`$ is a
measurable integrable real function on $`N`$, then
$`(u,n)\mapsto D(u\cdot n)`$ is integrable on $`U\times N`$.

**Proof.** Its integral in absolute value with respect to $`n`$ is the
constant $`\int_N|D(n)|\thinspace dn`$. Apply Fubini's theorem. $`\square`$

**Theorem.** Let $`h_i\colon N\to\mathbb R`$ be finitely many measurable
heights, $`\rho_i>0`$, $`\lambda_i\ge0`$, and $`c_t\colon N\to N`$ contractions
satisfying

$$
 h_i(u\cdot n)\le h_i(u\cdot c_t n)\le0\quad(t\ge0).
$$

For a nonnegative measurable weight $`W`$ suppose

$$
 D_\epsilon(n)=W(n)\exp((\rho+\epsilon\lambda)\cdot h(n))
$$

is integrable for every $`0<\epsilon\le1`$. Suppose that for a constant
$`C\ge0`$, for all sufficiently large $`t`$ and almost all $`n`$, one has

$$
 |b_t(n)|\le C\int_U W(u\cdot n)
 e^{(\rho+\lambda)\cdot h(u\cdot n)+(\rho-\lambda)\cdot h(u\cdot c_t n)}\thinspace du .
$$

There is a single integrable majorant of $`|b_t|`$ for all sufficiently
large $`t`$, with the inequality holding almost everywhere for each $`t`$.

**Proof.** Apply [[node:unitary_shimura.iwasawa_bounds|the scalar
inequality]] with a positive $`\epsilon\le1`$ such that
$`\rho-\epsilon\lambda\ge0`$ coordinatewise. The integrand is at most
$`D_\epsilon(u\cdot n)`$. By the lemma
$`C\int_U D_\epsilon(u\cdot n)\thinspace du`$ is integrable and gives the
required bound. $`\square`$

**Remark.** For real parabolics $`U`$ is the compact part of the Levi
acting on the opposite nilradical by conjugation. The displayed
estimate is the scalar inequality obtained from a tempered coefficient
bound and the compact integral expression of the Levi spherical function.
This theorem derives the uniform majorant in
[[node:unitary_shimura.section_coefficients|the open cell calculation]]
from that bound and ordinary scalar convergence.
