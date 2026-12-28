---
id: unitary_shimura.long_factorization
title: Factorization of the long operator by the identity evaluation formula
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pointwise_product
- unitary_shimura.positive_standard_module
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongFactorization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.eq_of_identity
  - Langlands.RealCoveringGroups.StandardIntegral.long_string
  - Langlands.RealCoveringGroups.StandardIntegral.long_word
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Factorization of the long operator by the identity evaluation formula

Let $`X,Y`$ be two modules and $`T:X\to Y`$ a simultaneous intertwiner.
Let $`\bar N\hookrightarrow G_0`$ be measurably embedded with measure
$`\mu`$, and let $`\Lambda`$ be a set of tests. Suppose that the functions
$`\phi_v(n,\ell)`$ are absolutely integrable in $`n`$ for every $`v\in X`$
and $`\ell\in\Lambda`$. Suppose the identities

$$
 q(Cv,\ell)=\int_{\bar N}\phi_v(n,\ell)\thinspace d\mu(n)
$$

determine $`T`$ uniquely among simultaneous intertwiners $`C:X\to Y`$.
For the [[node:unitary_shimura.positive_standard_module|long operator of a standard module]],
take $`\Lambda=E^\vee`$, $`q(y,\xi)=\xi(q_Y(y))`$, and
$`\phi_v(n,\xi)=\Lambda_E(\xi)(\Phi_v(n))`$ in the notation there.

**Theorem.** Suppose a string of parabolics, or a reduced Weyl expression,
has the adjacent identities and product measures of
[[node:unitary_shimura.pointwise_product|the pointwise product theorem]].
Write $`A`$ for the ordered product and $`V_0,V_r`$ for its source and target.
Suppose $`\mu_{0r}`$ is the image of $`\mu`$ on $`G_0`$ and suppose there
are intertwiners $`a:X\to V_0`$, $`b:V_r\to Y`$ with

$$
 F_0(av,n,\ell)=\phi_v(n,\ell),\qquad
 F_r(w,1,\ell)=q(bw,\ell).
$$

Then $`T=bAa`$. For the Weyl expression it suffices to have the
adjacent identities and multiplication formulas for the indicated
positive transformed parameters. In particular, for a parabolically
positive parameter, these cover every reduced expression whose
inversions avoid the Levi.

**Proof.** The measurable embedding identifies the terminal integral
and its absolute convergence with those on $`\bar N`$. Apply the
pointwise product theorem at $`x=1`$. For every $`v,\ell`$ it gives
$`q(bAav,\ell)=\int_{\bar N}\phi_v(n,\ell)\thinspace d\mu(n)`$.
Uniqueness gives the equality of intertwiners. Positivity of each
transformed parameter follows from
[[node:unitary_shimura.positive_parameter|positivity outside the Levi]].
$`\square`$
