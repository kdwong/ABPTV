---
id: unitary_shimura.pointwise_product
title: Factorization from absolute convergence at a single argument
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_construction
- unitary_shimura.parabolic_strings
- unitary_shimura.standard_factorization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PointwiseProduct
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.string_at
  - Langlands.RealCoveringGroups.StandardIntegral.word_at
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Factorization from absolute convergence at a single argument

Let $`A_{ji}`$ be simultaneous intertwiners between successive modules
along a string of parabolics $`P_0,\ldots,P_r`$. Let $`F_i(v,x,\ell)`$
be their scalar section realizations with test functional $`\ell`$.
Suppose the adjacent operators satisfy the integral identities

$$
 F_{i+1}(A_{i+1,i}w,x,\ell)
 =\int F_i(w,yx,\ell)\thinspace d\mu_{i,i+1}(y)
$$

for all $`w,x,\ell`$. Assume $`\mu_{00}=\delta_1`$ and multiplication
$`(b,a)\mapsto ab`$ sends
$`\mu_{i,i+1}\otimes\mu_{0i}`$ to $`\mu_{0,i+1}`$. Assume multiplication is measurable, singletons are measurable
and each measure is a countable sum of finite measures, as for
[[node:unitary_shimura.rank_one_construction|the direct integral]].

**Theorem.** Fix one triple $`v,x,\ell`$. If
$`y\mapsto F_0(v,yx,\ell)`$ is absolutely integrable for $`\mu_{0r}`$,
then

$$
 F_r(A_{r,r-1}\cdots A_{1,0}v,x,\ell)
   =\int F_0(v,yx,\ell)\thinspace d\mu_{0r}(y).
$$

The same assertion holds for any reduced expression of a Weyl group
element with the successive parameters transformed by the preceding
reflections. One may impose the adjacent identities only for roots
in a specified set containing the transformed roots of the word.
In particular the intermediate direct scalar integrals
need only be defined almost everywhere in the outer variables.

**Proof.** The empty product follows from the point mass at the
identity. For the inductive step pull back the last integral by
$`(b,a)\mapsto ab`$. By Fubini's theorem the inner integral in
$`a`$ converges absolutely for almost every $`b`$. Apply the induction
hypothesis at $`bx`$ for precisely these values of $`b`$. The outer
integral is the indicated coefficient by the last adjacent
identity. In a reduced expression the suffix is reduced and the
simple root of the first letter, transformed by the inverse suffix,
is positive. This gives the same induction for Weyl products. $`\square`$
