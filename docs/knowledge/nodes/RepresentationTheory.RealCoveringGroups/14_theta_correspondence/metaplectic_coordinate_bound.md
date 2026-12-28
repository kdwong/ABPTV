---
id: unitary_shimura.metaplectic_coordinate_bound
title: The Metaplectic Coordinate Bound of Lemma 14.8
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_principal_series
- unitary_shimura.distinguished_constituent_actions
- unitary_shimura.metaplectic_determinant_twists
- unitary_shimura.weyl_operator_comparison
- unitary_shimura.petite_simple_intertwiner
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.invariant_hermitian_forms
- unitary_shimura.normalized_rank_one_scalars
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticPrincipalSeriesBound
  declarations:
  - Langlands.RealCoveringGroups.lemma148_original_metaplectic
  - Langlands.RealCoveringGroups.lemma148_original_first_real_coordinate_le
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 14.8 and its proof, pp. 746-747
generality:
  reviewed: true
  prompt: Are the original actions, both signs, complex parameters, ordinary operator domain, and weak endpoints
    retained?
  verdict: Both genuine signs, the cover, the inherited real parameters, the ordinary values at zero and the weak endpoints are retained.
    The proof uses the unitarity implication of Theorem 13.10. Reversal of a reduced expression gives self-adjointness in a Weyl-invariant inner product.
    The argument requires neither an isometric identification of the reflection representation nor invertibility of the long operator.
tags:
- unitary-shimura
- abptv
---

# The Metaplectic Coordinate Bound of ABPTV 14.8

Let $`\mathrm{Mp}(2n,\mathbb R)`$ be the metaplectic double cover
of $`\mathrm{Sp}(2n,\mathbb R)`$, and let
$`J(\widetilde\delta,\nu)`$ be its distinguished genuine pseudospherical
constituent with parameter $`\nu\in\mathbb C^n`$. The two choices of
$`\widetilde\delta`$ have distinguished compact types
$`\det^{1/2}`$ and $`\det^{-1/2}`$, respectively.
The connected double covers, their covering projections, and their genuine
inducing types are prescribed. We consider the distinguished subquotient of the normalized principal series
with its compact action and differentiated Lie algebra action.

Unitarizability means existence of a positive definite Hermitian form
invariant under the original compact action and skew invariant under
the original real Lie algebra action.

**Prescribed comparisons.** The real factor in the Levi centralizing
the imaginary parameter is supplied with its inherited real coordinates.
Write $`\widetilde M`$ for the finite Cartan and $`\mu`$ for the
specified petite compact type. Its multiplicity space is
$`\mathrm{Hom}_{\widetilde M}(\mu|_{\widetilde M},\widetilde\delta)`$,
with the normalized Weyl action of Section 10.
Its associated linear root system is of type $`B_m`$, with simple-coroot
pairings $`x_i-x_{i+1}`$ and $`2x_m`$. These pairings are proved from
the actual type-$`B_m`$ coordinate root set. For the plus sign, the
original petite compact type of highest weight
$`(1/2,\ldots,1/2,-3/2)`$ has multiplicity representation isomorphic
to the complexified reflection representation by [[node:unitary_shimura.metaplectic_determinant_twists|Lemma 12.5]]. For the
minus sign, use the dual compact type. The formal deduction is quantified
over these prescribed original actions and the complex-linear Weyl
equivariant identification of their reflection multiplicity; it does not
assert a new construction of those actions or of that identification.

**Admitted prerequisites.** The implication (8.3)(a)--(b) passes
unitarity to this real factor. [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) supplies the necessary condition for unitarity.
Factorization (13.12) is assumed. The simple factors, including their
ordinary values at zero, are given by
[[node:unitary_shimura.petite_simple_intertwiner|Proposition 13.18]].

**Lemma (ABPTV, [Lemma 14.8](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Suppose
that exactly the first $`m\geq1`$ coordinates of $`\nu`$ are real and
that $`\nu_1\geq\cdots\geq\nu_m\geq0`$. If

$$
\nu_m>\frac12
\quad\text{or}\quad
\nu_i-\nu_{i+1}>1\quad\text{for some }1\leq i<m,
$$

then $`J(\widetilde\delta,\nu)`$ is not unitarizable.

**Proof.** Suppose that the original constituent is unitarizable.
The Section 8 implication gives a unitary real metaplectic factor
with coordinates $`x_i=\nu_i`$, $`1\leq i\leq m`$.
Let $`E`$ be its prescribed petite multiplicity space, let $`c`$
be its positive definite compact multiplicity inner product, and let
$`T(q)`$ denote its normalized long operator at a real parameter $`q`$.
[Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) gives opposition of the parameter and
$`c(v,T(q)v)\geq0`$ for every $`v\in E`$.

Let $`W`$ be the Weyl group of the associated root system and
$`\sigma`$ its action on $`E`$. Define

$$
d(v,u)=\sum_{w\in W} c(\sigma(w)v,\sigma(w)u).
$$

The term for the identity shows that $`d`$ is positive definite.
Right translation permutes the terms, so $`d`$ is $`W`$-invariant.
Every simple reflection acts by a $`d`$-unitary involution and is thus
self-adjoint. For a simple root $`\alpha`$, let $`\kappa_\alpha`$ be the
minimal weight, equal to $`0`$ or $`1/2`$. By [[node:unitary_shimura.petite_simple_intertwiner|Proposition 13.18]] the simple
factor at each real argument $`z\geq0`$ is

$$
S_\alpha((1-\kappa_\alpha)z)=
\frac{1+z\sigma(s_\alpha)}{1+z}.
$$

It too is self-adjoint for $`d`$.

We claim that $`T(p)`$ is self-adjoint for $`d`$ whenever $`p`$ is dominant
and $`w_0p=-p`$, where $`w_0`$ is the longest element of $`W`$.
Write $`w_0=s_1\cdots s_N`$ as a reduced expression and let $`\alpha_j`$
be the simple root of $`s_j`$. By (13.12), the argument of the $`j`$th
factor in associated-root coordinates is $`\langle p,\beta_j^\vee\rangle`$
with

$$
\beta_j^\vee=s_N\cdots s_{j+1}\alpha_j^\vee.
$$

These coroots are positive. Since $`w_0^{-1}=w_0`$, reversing the word
gives another reduced expression for $`w_0`$. The coroot at the
corresponding position is

$$
s_1\cdots s_{j-1}\alpha_j^\vee=-w_0\beta_j^\vee.
$$

Its pairing with $`p`$ is unchanged because $`-w_0^{-1}p=p`$.
Thus reversal gives the adjoint product at the same parameter.
Factorization (13.12) identifies both products with $`T(p)`$.

In particular $`T(q)`$ admits a $`d`$-orthonormal eigenbasis with real
eigenvalues. If $`T(q)v=av`$ and $`v\ne0`$, then
$`0\leq c(v,T(q)v)=a c(v,v)`$, whence $`a\geq0`$. It follows that
$`d(u,T(q)u)\geq0`$ for every $`u\in E`$, including when $`T(q)`$ is singular.

By [[node:unitary_shimura.metaplectic_determinant_twists|Lemma 12.5]], $`E`$ is isomorphic to the complexified reflection
representation. Pull back $`d`$ along this isomorphism and choose an
orthonormal basis. The finite reflection obstruction in the proof of
[Lemma 14.6](https://doi.org/10.1090/S0894-0347-06-00530-3)
now gives $`x_i-x_{i+1}\leq1`$ for every $`i<m`$ and $`2x_m\leq1`$.
Either strict inequality in the hypothesis contradicts these bounds.
This proves the assertion for both genuine signs. $`\square`$

**Corollary.** Under the same comparisons, a unitary constituent satisfies

$$
\nu_1\leq m-\frac12\leq n-\frac12.
$$

**Proof.** The preceding lemma gives $`\nu_m\leq1/2`$ and
$`\nu_i-\nu_{i+1}\leq1`$. Summing the latter inequalities gives
$`\nu_1\leq(m-1)+\nu_m\leq m-1/2`$.
Since $`m\leq n`$, the second inequality follows. $`\square`$
