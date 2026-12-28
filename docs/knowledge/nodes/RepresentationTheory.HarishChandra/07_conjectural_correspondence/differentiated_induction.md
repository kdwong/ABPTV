---
id: unitary_shimura.differentiated_induction
title: Differentiation of Induced Right Translations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.smooth_compact_realization
  - unitary_shimura.smooth_locally_finite
lean:
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.Induction.DifferentiatedInduction
    - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedActionReparametrization
  declarations:
    - Langlands.RealCoveringGroups.rightTranslationDerivative
    - Langlands.RealCoveringGroups.rightTranslationDerivative_eq_invariantField
    - Langlands.RealCoveringGroups.contMDiff_rightTranslationDerivative
    - Langlands.RealCoveringGroups.rightTranslationDerivative_mem_coindV
    - Langlands.RealCoveringGroups.rightTranslationDerivative_covariant
    - Langlands.RealCoveringGroups.rightTranslationDerivative_mem_kFiniteVectors
    - Langlands.RealCoveringGroups.rightTranslationDerivative_lie
    - Langlands.RealCoveringGroups.differentiatedInducedAction
    - Langlands.RealCoveringGroups.differentiatedInducedAction_tmul_apply
    - Langlands.RealCoveringGroups.differentiatedInducedAction_covariant
    - Langlands.RealCoveringGroups.differentiatedInducedAction_eq_finiteOrbitDerivative
    - Langlands.RealCoveringGroups.differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative
    - Langlands.RealCoveringGroups.exists_equiv_differentiatedInduction_comp_surjective
    - Langlands.RealCoveringGroups.exists_equiv_differentiatedInduction_inducing_comp_surjective
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Principal series on p. 703, Definition 5.5, and Conjecture 7.1
tags:
  - unitary-shimura
  - abptv
---

# Differentiation of Induced Right Translations

Let $`G`$ be a real Lie group, let $`\phi:B\to G`$ be a group
homomorphism, and let $`\sigma`$ be a representation of $`B`$ on a
finite-dimensional complex vector space $`V`$. A smooth function
$`f:G\to V`$ satisfies the inducing condition if
$`f(\phi(b)g)=\sigma(b)f(g)`$ for every $`b\in B`$ and $`g\in G`$.
For $`X\in\mathrm{Lie}(G)`$, define $`D_X f`$ by

$$
 (D_X f)(g)=d_e\bigl(t\mapsto f(gt)\bigr)(X).
$$

Write $`R(k)f(g)=f(gk)`$ for right translation.

**Proposition.** If $`f`$ is smooth, then $`D_X f`$ is smooth. If $`f`$
satisfies the inducing condition, so does $`D_X f`$. For every smooth $`f`$,
every $`k\in G`$, and all $`X,Y\in\mathrm{Lie}(G)`$,

$$
 D_{[X,Y]}f=D_XD_Y f-D_YD_Xf,
 \qquad R(k)D_X f=D_{\mathrm{Ad}(k)X}R(k)f.
$$

The operators $`D_X`$ preserve the smooth $`K`$-finite induced space for
every subgroup $`K`$ of $`G`$. They extend complex-linearly to an action
of the complexified Lie algebra on this space, with the same covariance
identity for the complexified adjoint action.

**Proof.** The chain rule identifies $`D_X f`$ with differentiation along
the left-invariant vector field with value $`X`$ at the identity.
Smoothness and the bracket formula follow from the corresponding
properties of differentiation along smooth vector fields and the definition
of the Lie bracket on left-invariant fields. Differentiating
$`f(\phi(b)gt)=\sigma(b)f(gt)`$ at the identity in the variable $`t`$
gives the inducing condition for $`D_X f`$.
For covariance, apply the chain rule to
$`f((gt)k)=f((gk)(k^{-1}tk))`$. The differential of conjugation at the
identity is the adjoint action. Replacing $`X`$ in this identity by
$`\mathrm{Ad}(k)X`$ gives the asserted formula.

Let $`W`$ be the complex span of the $`K`$-translates of a smooth
$`K`$-finite function. The sum $`U=\sum_j D_{X_j}W`$, where the $`X_j`$
form a real basis of $`\mathrm{Lie}(G)`$, is finite dimensional.
It contains $`D_Yw`$ for every $`Y\in\mathrm{Lie}(G)`$ and $`w\in W`$
by real linearity in $`Y`$. For $`k\in K`$, covariance sends $`D_Yw`$ to
$`D_{\mathrm{Ad}(k)Y}R(k)w`$, which belongs to $`U`$.
Thus $`U`$ is $`K`$-invariant. Since each $`D_X`$ is complex linear in
the function, the bracket and covariance identities extend to the
complexification. $`\square`$

**Corollary.** Let $`q:K'\to K`$ be a surjective group homomorphism, and
let $`i:K\to G`$ determine the compact action on the induced space. The
identity on the original functions identifies the smooth finite induced
space for $`i\circ q`$ with the pullback along $`q`$ of the smooth finite
induced space for $`i`$. This identification intertwines the complexified
Lie algebra actions of $`G`$.

**Proof.** The two spaces have the same functions by the
[[node:unitary_shimura.smooth_compact_realization|surjective change of the acting group]].
For each real Lie algebra element $`X`$, the value $`(D_Xf)(g)`$ is
computed from the same function $`f`$ and the same right translation in
$`G`$. Hence the identification commutes with $`D_X`$. Complex linearity
gives the assertion for the complexified Lie algebra. $`\square`$

**Corollary.** Let $`u:B'\to B`$ be a surjective homomorphism. Replacing
the inducing maps $`\phi`$ and $`\sigma`$ by $`\phi\circ u`$ and
$`\sigma\circ u`$ gives the same smooth compact-finite functions
and the same differentiated right action.

**Proof.** Surjectivity identifies the two inducing conditions on
functions on $`G`$. Smoothness and compact finiteness are therefore
unchanged, and the derivative is taken on the same function. $`\square`$

**Proposition.** Let $`i:K\to G`$ be a smooth homomorphism of real Lie
groups. Let $`S`$ be a smooth finite-dimensional $`K`$-invariant subspace
of the induced space, where $`K`$ acts by right translation through $`i`$.
For every $`f\in S`$ and every $`X\in\mathrm{Lie}(K)`$, the derivative
at the identity of the orbit map $`k\mapsto R(i(k))f`$, viewed in the
induced space, is $`D_{d i(X)}f`$. More generally, if $`j`$ is an intertwiner
from a finite-dimensional smooth $`K`$-representation $`U`$ into the induced
space, then $`j`$ sends the compact orbit derivative of $`v\in U`$ in direction
$`X`$ to $`D_{di(X)}j(v)`$.

**Proof.** For any $`g\in G`$, evaluation at $`g`$ is a continuous
linear map on $`S`$, which carries the orbit map to
$`k\mapsto f(g\thinspace i(k))`$. By the chain rule, its derivative in direction
$`X`$ is the derivative of $`t\mapsto f(gt)`$ in direction $`d i(X)`$.
Evaluation at every $`g`$ therefore agrees with $`D_{d i(X)}f`$. For an
intertwiner $`j`$, the same calculation uses the continuous linear map
$`u\mapsto j(u)(g)`$ on $`U`$. Equivariance sends the compact orbit of $`v`$ to
the right translates of $`j(v)`$, so the chain rule gives the stated identity.
$`\square`$
