---
id: unitary_shimura.harish_chandra_modules
title: Algebraic Harish-Chandra pairs and modules
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionGenerators
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraSubquotients
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactRealForm
  declarations:
  - Langlands.RealCoveringGroups.IsFinitelyGeneratedLieAction
  - Langlands.RealCoveringGroups.envelopingAction_ι_apply
  - Langlands.RealCoveringGroups.realLieAction
  - Langlands.RealCoveringGroups.realLieAction_apply
  - Langlands.RealCoveringGroups.ComplexAffineGroup
  - Langlands.RealCoveringGroups.ComplexAffineGroup.IsRational
  - Langlands.RealCoveringGroups.ComplexAffineGroup.FiniteMultiplicities
  - Langlands.RealCoveringGroups.ComplexAffineGroup.IsReductive
  - Langlands.RealCoveringGroups.ComplexAffineGroup.HasDifferential
  - Langlands.RealCoveringGroups.ComplexAffineGroup.isRational_of_coaction
  - Langlands.RealCoveringGroups.ComplexAffineGroup.isRational_iff_existsUnique_coaction
  - Langlands.RealCoveringGroups.ComplexAffineGroup.rationalAction
  - Langlands.RealCoveringGroups.ComplexAffineGroup.comoduleEquivRational
  - Langlands.RealCoveringGroups.ComplexAffineGroup.coaction_commute_iff
  - Langlands.RealCoveringGroups.ComplexAffineGroup.comoduleHomEquiv
  - Langlands.RealCoveringGroups.ComplexAffineGroup.IsRational.existsUnique_differential
  - Langlands.RealCoveringGroups.ComplexAffineGroup.hasDifferential_of_coaction
  - Langlands.RealCoveringGroups.HarishChandraPair
  - Langlands.RealCoveringGroups.IsGKModule
  - Langlands.RealCoveringGroups.IsHarishChandraModule
  - Langlands.RealCoveringGroups.isHarishChandraModule_iff_of_simple
  - Langlands.RealCoveringGroups.isGKModule_iff_of_coaction
  - Langlands.RealCoveringGroups.ComplexAffineGroup.Dense.stable
  - Langlands.RealCoveringGroups.ComplexAffineGroup.Dense.simple_iff
  - Langlands.RealCoveringGroups.ComplexAffineGroup.Dense.intertwiningEquiv
  - Langlands.RealCoveringGroups.ComplexAffineGroup.Dense.covariant
  - Langlands.RealCoveringGroups.ComplexAffineGroup.Dense.existsUnique_extension
  - Langlands.RealCoveringGroups.JointRepresentation.restrictGroup
  - Langlands.RealCoveringGroups.JointRepresentation.isIsomorphic_restrictGroup_iff
  - Langlands.RealCoveringGroups.IsGKModule.of_subquotient
  - Langlands.RealCoveringGroups.ComplexAffineGroup.Dense.semisimple
  - Langlands.RealCoveringGroups.ComplexAffineGroup.Dense.extension_of_injective
  - Langlands.RealCoveringGroups.IsGKModule.simple_subquotient
  - Langlands.RealCoveringGroups.IsCompactRealForm
  - Langlands.RealCoveringGroups.IsCompactRealForm.existsUnique_rational_extension
  - Langlands.RealCoveringGroups.IsCompactRealForm.smooth_restriction
  - Langlands.RealCoveringGroups.IsCompactRealForm.admissible_iff
  - Langlands.RealCoveringGroups.ComplexifiedPair
  - Langlands.RealCoveringGroups.ComplexifiedPair.finite_derivative
  - Langlands.RealCoveringGroups.ComplexifiedPair.existsUnique_action
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 5.5 and its following discussion, p. 718; Theorem 13.10, p. 738
  - artifact: mit-18-757-2023-lecture5
    locator: Definition 5.7, p. 30; finite-cover compact-group convention retained explicitly
generality:
  reviewed: true
  prompt: Does the rational action include every component and the actual covering kernel?
  verdict: >-
    The coefficients are regular on the entire group. The differential is
    evaluation of a left-invariant derivation at the counit. The specified
    compact real form embeds injectively, including on the covering kernel.
tags:
- unitary-shimura
- abptv
---

# Algebraic Harish-Chandra pairs and modules

**Definition.** Let $`K`$ be a possibly disconnected complex reductive affine
algebraic group. We write $`A=\mathbb C[K]`$, $`\Delta:A\to A\otimes A`$ for
comultiplication, and $`\epsilon:A\to\mathbb C`$ for evaluation at the identity.
The algebra $`A`$ is reduced and of finite type. Its complex points are the
algebra homomorphisms $`A\to\mathbb C`$. We use the characteristic-zero
criterion for reductivity that every finite-dimensional rational
representation of $`K`$ is completely reducible.

Write $`\mathfrak k=\mathrm{Lie}(K)`$ for the Lie algebra of
left-invariant derivations of $`A`$. The tangent vector associated to
$`Y\in\mathfrak k`$ is $`Y_e=\epsilon\circ Y`$. It satisfies

$$
 Y_e(ab)=\epsilon(a)Y_e(b)+Y_e(a)\epsilon(b).
$$

Conversely, a derivation $`D`$ at $`\epsilon`$ extends to the left-invariant
derivation $`(1\otimes D)\Delta`$. Conjugation by $`k\in K`$ acts on tangent
vectors by pullback of functions along $`x\mapsto kxk^{-1}`$.

A representation $`\rho`$ of $`K`$ on a complex vector space $`V`$ is
**rational** if every vector belongs to a finite-dimensional invariant
subspace and every coefficient $`c_{\ell,v}(k)=\ell(\rho(k)v)`$, for $`v\in V`$
and $`\ell\in V^*`$, is regular. The differential is characterized by

$$
 \ell(d\rho(Y)v)=Y_e(c_{\ell,v}).
$$

A **right coaction** of $`A`$ on $`V`$ is a linear map
$`\delta:V\to V\otimes A`$ satisfying
$`(\delta\otimes1)\delta=(1\otimes\Delta)\delta`$ and
$`(1\otimes\epsilon)\delta=1_V`$.

**Proposition.** A representation $`\rho`$ of $`K`$ on $`V`$ is rational if and
only if there is a unique right coaction $`\delta`$ of $`A`$ on $`V`$ such that
$`\rho(k)=(1\otimes\mathrm{ev}_k)\delta`$ for every $`k\in K`$.
For each $`Y\in\mathfrak k`$ the unique differential in the preceding
definition is $`d\rho(Y)=(1\otimes Y_e)\delta`$.

**Proof.** Suppose that $`\rho`$ is rational. For $`v\in V`$, choose a
finite-dimensional invariant subspace containing $`v`$ with basis
$`e_1,\ldots,e_m`$. Write $`\rho(k)v=\sum_i a_i(k)e_i`$. Each coordinate
function $`a_i`$ belongs to $`A`$, since the coordinate functional extends
linearly to $`V`$. The tensor $`\sum_i e_i\otimes a_i`$ is uniquely determined
by its evaluations at all $`k`$. Indeed, in any basis of $`V`$ these evaluations
determine each coefficient in $`A`$. Hence $`\delta(v)=\sum_i e_i\otimes a_i`$
is independent of the choices and depends linearly on $`v`$.
Evaluation at $`1`$ gives the counit identity. Evaluation at $`(k,l)`$ of
the two sides of coassociativity gives $`\rho(k)\rho(l)v`$ and $`\rho(kl)v`$,
respectively. Successive evaluation in the two factors separates tensors,
so the representation law proves coassociativity.

Conversely, write $`\delta(v)=\sum_i v_i\otimes a_i`$ as a finite sum.
The span of the orbit of $`v`$ is contained in the span of the $`v_i`$ and
is invariant. Each coefficient is the evaluation of
$`(\ell\otimes1)\delta(v)\in A`$. Applying $`Y_e`$ gives
$`\ell((1\otimes Y_e)\delta(v))`$. Since linear functionals separate
vectors, this also proves uniqueness of the differential. $`\square`$

**Definition.** A **Harish-Chandra pair** consists of $`K`$, a finite-dimensional
complex Lie algebra $`\mathfrak g`$, a rational action $`\mathrm{Ad}`$ of
$`K`$ by Lie algebra automorphisms of $`\mathfrak g`$, and a $`K`$-equivariant Lie
algebra embedding $`\iota:\mathfrak k\hookrightarrow\mathfrak g`$ such that

$$
 d\mathrm{Ad}(Y)X=[\iota(Y),X]
 \qquad(Y\in\mathfrak k,\space X\in\mathfrak g).
$$

A **$`(\mathfrak g,K)`$-module** is a complex vector space $`V`$ with a rational
action $`\rho`$ of $`K`$ and a Lie algebra homomorphism
$`\sigma:\mathfrak g\to\mathrm{End}_{\mathbb C}(V)`$ satisfying

$$
 \rho(k)\sigma(X)v=\sigma(\mathrm{Ad}(k)X)\rho(k)v,\qquad
 d\rho(Y)v=\sigma(\iota(Y))v
$$

for all $`k\in K`$, $`X\in\mathfrak g`$, $`Y\in\mathfrak k`$ and $`v\in V`$.
It is a **Harish-Chandra module** if it is finitely generated over
$`U(\mathfrak g)`$ and $`\dim_{\mathbb C}\mathrm{Hom}_K(\tau,V)<\infty`$
for every irreducible finite-dimensional rational representation $`\tau`$
of the entire group $`K`$.

**Proposition.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair, let $`C`$ be a
group and let $`r:C\to K`$ be a homomorphism with Zariski dense image.
For rational actions, restriction along $`r`$ preserves and reflects invariant
subspaces and intertwining maps. In particular, two rational joint
actions are isomorphic if and only if their restrictions are isomorphic.
Let $`V`$ be a $`(\mathfrak g,K)`$-module
with finite multiplicities. On every simple subquotient of $`V`$ for the
joint action of $`\mathfrak g`$ and $`C`$, there is a unique rational action
of $`K`$ extending the $`C`$-action and making the subquotient a Harish-Chandra
module for the induced Lie algebra action.

**Proof.** For a $`C`$-stable subspace $`W`$ and $`w\in W`$, every coefficient
of the image of $`\rho(k)w`$ in $`V/W`$ vanishes on $`r(C)`$. Regularity and
density give vanishing on $`K`$. Applying the same argument to the graph of
a linear map proves the assertion on intertwiners. Restriction leaves the
Lie algebra action unchanged, so the assertion also applies to joint
isomorphisms.

Write the subquotient as $`S/N`$ for stable subspaces $`N\subset S\subset V`$.
Both are $`K`$-stable by the first assertion. The rational quotient action is
unique by density. Given a lift $`s\in S`$ of a vector of $`S/N`$, pull a
functional on $`S/N`$ back to $`S`$ and extend it linearly to $`V`$.
Differentiating its coefficient at $`s`$ gives the required differential
identity on the quotient. Covariance follows from stability under both
actions. Since $`V`$ is the sum of its finite-dimensional semisimple
$`K`$-submodules, the quotient admits a $`K`$-equivariant section into $`S`$.
Composition with the section and the inclusion $`S\subset V`$ embeds each
multiplicity space into the corresponding space for $`V`$.

Finally, a nonzero vector of $`S/N`$ lies in a finite-dimensional $`K`$-submodule
$`F`$. Covariance makes $`U(\mathfrak g)F`$ stable under $`K`$. Joint simplicity
implies $`U(\mathfrak g)F=S/N`$, which proves finite generation. $`\square`$

**Compact real forms in normalized induction.** For the real group $`G`$ let
$`\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathrm{Lie}(G)`$. Fix a compact
Lie group $`C`$ and a smooth homomorphism $`i:C\to G`$ with finite kernel. The
specified complexification consists of an algebraic pair as above and an
injective homomorphism $`r:C\to K`$ with Zariski dense image. Restriction
identifies $`A`$ with the smooth functions on $`C`$ whose right translates span
a finite-dimensional space. The identification
$`\mathbb C\otimes_{\mathbb R}\mathrm{Lie}(C)\simeq\mathfrak k`$ agrees
with differentiation of these restrictions, with $`di`$ under $`\iota`$, and
with the adjoint action of $`i(C)`$ on $`\mathfrak g`$.

On each finite-dimensional subspace of the
[[node:unitary_shimura.smooth_locally_finite|compact-finite realization]]
stable under $`C`$, the matrix coefficients extend uniquely to regular
functions on $`K`$. Density gives the representation law and agreement on
overlaps. The tangent identification then gives the algebraic differential.
This construction uses the specified complexification. It does not assert
the existence of a complexification for arbitrary input data. In a genuine
double cover the nonidentity element of the covering kernel still acts by
$`-1`$.

**Lemma (differentiation on a compact type).** Let $`(V,\pi,\sigma)`$
be a $`(\mathfrak g,K)`$-module for this pair. Let $`(U,\mu)`$ be a smooth
finite-dimensional complex representation of $`C`$. For every
$`f\in\mathrm{Hom}_C(U,V)`$, every $`u\in U`$ and every
$`Y\in\mathrm{Lie}(C)`$ one has

$$
 f(d\mu(Y)u)=\sigma(\iota(dr(Y)))f(u).
$$

**Proof.** For any $`\ell\in V^*`$ the regular coefficient
$`k\mapsto\ell(\pi(k)f(u))`$ restricts on $`C`$ to
$`c\mapsto(\ell\circ f)(\mu(c)u)`$. By the tangent identification, the
derivative of this restriction in the direction $`Y`$ at the identity is
$`\ell(\sigma(\iota(dr(Y)))f(u))`$. The second expression gives
$`\ell(f(d\mu(Y)u))`$. Linear functionals separate vectors. $`\square`$

**Source.** [ABPTV, Definition 5.5 and Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3)
use this representation-theoretic setting. For the compact-group convention
see [MIT 18.757, Lecture 5, Definition 5.7](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec05.pdf).
