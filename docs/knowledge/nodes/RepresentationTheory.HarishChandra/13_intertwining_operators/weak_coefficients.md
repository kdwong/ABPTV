---
id: unitary_shimura.weak_coefficients
title: The contracted estimate from the weak inequality on the Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_estimate
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.WeakCoefficients
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.weak_coefficient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The contracted estimate from the weak inequality on the Levi

Use the measures, action, height identities, monotonicity and scalar
convergence of [[node:unitary_shimura.tempered_estimate|the tempered estimate]].
Write $`R(n)=\rho_P(\log a_P(n))`$ and
$`L(n)=\mathrm{Re}\nu(\log a_P(n))`$. Let $`z,z'`$ be scalar functions
on $`\bar N`$ of absolute values $`\exp(R+L)`$ and $`\exp(R-L)`$, respectively.
Let $`\ell\ge 0`$ be a length on the Levi group $`M`$. Suppose

$$
 \ell(y^{-1}x)\le \ell(y)+\ell(x),\qquad
 \ell(m(n))\le B(1-L(n)),\qquad B\ge 0.
$$

**Lemma.** If the scalar function $`f:M\to\mathbb C`$ satisfies the
weak inequality

$$
 |f(x)|\le C(1+\ell(x))^d\Xi_M(x),\qquad C\ge 0,\space d\in\mathbb N,
$$

then

$$
 z(n)z'(c_t n)f(m(c_t n)^{-1}m(n))
$$

admits an integrable majorant independent of sufficiently large $`t`$.

**Proof.** Monotonicity and nonnegativity of the coordinates of
$`\mathrm{Re}\nu`$ give $`L(n)\le L(c_t n)\le 0`$ for $`t\ge 0`$.
Thus

$$
 1+\ell(m(c_t n)^{-1}m(n))\le (1+2B)(1-L(n)).
$$

Apply the tempered estimate with invariant weight $`(1-L)^d`$ and
constant $`C(1+2B)^d`$. $`\square`$
