---
id: unitary_shimura.meromorphic_factorization
title: Meromorphic continuation of an operator product
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.parabolic_integrals
- harish_chandra.finite_multiplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.MeromorphicFactorization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.meromorphic_identity
  - Langlands.RealCoveringGroups.StandardIntegral.meromorphic_comp
  - Langlands.RealCoveringGroups.StandardIntegral.continued_comp
  - Langlands.RealCoveringGroups.StandardIntegral.continued_pair
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Meromorphic continuation of an operator product

**Definition.** In the compact realization of induction the vector spaces
and compact actions are constant along a spectral line. A family of linear
maps $`A(z)\colon V\to W`$ is weakly meromorphic on a domain $`D\subseteq\mathbb C`$
if $`z\mapsto f(A(z)v)`$ is meromorphic there for all $`v\in V`$ and $`f\in W^*`$.

**Lemma.** For two meromorphic scalar functions on a connected domain,
agreement near one point implies equality on a punctured neighbourhood of
each point. For two weakly meromorphic operator families $`A(z),B(z)`$
with composable values, suppose for each $`v`$ that the $`A(z)v`$ all lie in
a fixed finite-dimensional subspace $`W_v`$. Then $`B(z)A(z)`$ is weakly
meromorphic. Scalar continuity of the factors at $`z_0`$ likewise implies
scalar continuity of their composite at $`z_0`$.

**Proof.** The order of the difference is infinite near the first point.
By the identity principle it is infinite throughout the domain. Next,
choose a basis $`w_j`$ of $`W_v`$ and extend its dual coordinate forms
$`\lambda_j`$ to the ambient vector space. For each $`f`$,

$$
 f(B(z)A(z)v)=\sum_j\lambda_j(A(z)v)\thinspace f(B(z)w_j).
$$

A finite sum of products preserves meromorphicity and continuity. $`\square`$

**Theorem.** Let $`A(z),B(z),C(z)`$ be weakly meromorphic families of
intertwiners, with the finite-dimensional condition of the lemma.
Assume the hypotheses of [[node:unitary_shimura.parabolic_integrals|integral composition]]
near one point of the domain. Wherever all scalar coefficients are
continuous the equality $`C(z)=B(z)A(z)`$ holds.

**Proof.** The integral formula gives the equality near the prescribed
point. Apply the lemma to the individual coefficients. At a point of
continuity the limits on a punctured neighbourhood agree. Linear
functionals separate vectors. $`\square`$

**Corollary.** In the preceding theorem suppose the families are
homomorphisms of $`(\mathfrak g,K)`$-modules with fixed compact actions.
If $`V`$ is rational for the reductive group $`K`$ and $`W`$ has finite
multiplicities, the finite-dimensional condition may be omitted.

**Proof.** Apply [[node:harish_chandra.finite_multiplicity|finite multiplicities]]
to the compact intertwiners $`A(z)`$. $`\square`$

The assertion presupposes meromorphic continuation of individual
operators. It makes no choice of values at poles.
