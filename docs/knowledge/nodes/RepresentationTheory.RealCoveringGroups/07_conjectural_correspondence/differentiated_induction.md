---
id: unitary_shimura.differentiated_induction
title: Differentiation of Induced Right Translations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.smooth_compact_realization
  - unitary_shimura.smooth_locally_finite
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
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
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Principal series on p. 703, Definition 5.5, and Conjecture 7.1
tags:
  - unitary-shimura
  - abptv
---

# Differentiation of Induced Right Translations

Let \(G\) be a real Lie group, let \(\phi:B\to G\) be a group
homomorphism, and let \(\sigma\) be a representation of \(B\) on a
finite-dimensional complex vector space \(V\). A smooth function
\(f:G\to V\) satisfies the inducing condition if
\(f(\phi(b)g)=\sigma(b)f(g)\) for every \(b\in B\) and \(g\in G\).
For \(X\in\operatorname{Lie}(G)\), define \(D_X f\) by
\[
 (D_X f)(g)=d_e\bigl(t\mapsto f(gt)\bigr)(X).
\]
Write \(R(k)f(g)=f(gk)\) for right translation.

**Proposition.** If \(f\) is smooth, then \(D_X f\) is smooth. If \(f\)
satisfies the inducing condition, so does \(D_X f\). For every smooth \(f\),
every \(k\in G\), and all \(X,Y\in\operatorname{Lie}(G)\),
\[
 D_{[X,Y]}f=D_XD_Y f-D_YD_Xf,
 \qquad R(k)D_X f=D_{\operatorname{Ad}(k)X}R(k)f.
\]
The operators \(D_X\) preserve the smooth \(K\)-finite induced space for
every subgroup \(K\) of \(G\). They extend complex-linearly to an action
of the complexified Lie algebra on this space, with the same covariance
identity for the complexified adjoint action.

**Proof.** The chain rule identifies \(D_X f\) with differentiation along
the left-invariant vector field with value \(X\) at the identity.
Smoothness and the bracket formula follow from the corresponding
properties of differentiation along smooth vector fields and the definition
of the Lie bracket on left-invariant fields. Differentiating
\(f(\phi(b)gt)=\sigma(b)f(gt)\) at the identity in the variable \(t\)
gives the inducing condition for \(D_X f\).
For covariance, apply the chain rule to
\(f((gt)k)=f((gk)(k^{-1}tk))\). The differential of conjugation at the
identity is the adjoint action. Replacing \(X\) in this identity by
\(\operatorname{Ad}(k)X\) gives the asserted formula.

Let \(W\) be the complex span of the \(K\)-translates of a smooth
\(K\)-finite function. The sum \(U=\sum_j D_{X_j}W\), where the \(X_j\)
form a real basis of \(\operatorname{Lie}(G)\), is finite dimensional.
It contains \(D_Yw\) for every \(Y\in\operatorname{Lie}(G)\) and \(w\in W\)
by real linearity in \(Y\). For \(k\in K\), covariance sends \(D_Yw\) to
\(D_{\operatorname{Ad}(k)Y}R(k)w\), which belongs to \(U\).
Thus \(U\) is \(K\)-invariant. Since each \(D_X\) is complex linear in
the function, the bracket and covariance identities extend to the
complexification. \(\square\)

**Proposition.** Let \(i:K\to G\) be a smooth homomorphism of real Lie
groups. Let \(S\) be a smooth finite-dimensional \(K\)-invariant subspace
of the induced space, where \(K\) acts by right translation through \(i\).
For every \(f\in S\) and every \(X\in\operatorname{Lie}(K)\), the derivative
at the identity of the orbit map \(k\mapsto R(i(k))f\), viewed in the
induced space, is \(D_{d i(X)}f\). More generally, if $j$ is an intertwiner
from a finite-dimensional smooth $K$-representation $U$ into the induced
space, then $j$ sends the compact orbit derivative of $v\in U$ in direction
$X$ to $D_{di(X)}j(v)$.

**Proof.** For any \(g\in G\), evaluation at \(g\) is a continuous
linear map on \(S\), which carries the orbit map to
\(k\mapsto f(g\,i(k))\). By the chain rule, its derivative in direction
\(X\) is the derivative of \(t\mapsto f(gt)\) in direction \(d i(X)\).
Evaluation at every \(g\) therefore agrees with \(D_{d i(X)}f\). For an
intertwiner $j$, the same calculation uses the continuous linear map
$u\mapsto j(u)(g)$ on $U$. Equivariance sends the compact orbit of $v$ to
the right translates of $j(v)$, so the chain rule gives the stated identity.
\(\square\)
