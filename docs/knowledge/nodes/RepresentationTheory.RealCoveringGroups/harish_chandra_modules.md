---
id: unitary_shimura.harish_chandra_modules
title: "Harish-Chandra modules for a real Lie group and a compact group"
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.smooth_locally_finite
  - unitary_shimura.invariant_hermitian_forms
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
  declarations:
    - Langlands.RealCoveringGroups.IsFinitelyGeneratedLieAction
    - Langlands.RealCoveringGroups.envelopingAction_ι_apply
    - Langlands.RealCoveringGroups.realLieAction
    - Langlands.RealCoveringGroups.realLieAction_apply
    - Langlands.RealCoveringGroups.IsHarishChandraModule
    - Langlands.RealCoveringGroups.IsHarishChandraModule.isSmoothLocallyFinite
    - Langlands.RealCoveringGroups.IsHarishChandraModule.isAdmissible
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 5.5 and its following discussion, p. 718; Theorem 13.10, p.
      738
  - artifact: mit-18-757-2023-lecture5
    locator: Definition 5.7, p. 30; finite-cover compact-group convention retained
      explicitly
generality:
  reviewed: true
  prompt: "Are the compact differential and the adjoint action derived from the actual Lie groups?"
  verdict: "Yes. The differential is the manifold derivative at the identity, the real Lie algebras are the actual tangent Lie algebras, and covariance uses the derivative of actual group conjugation. No independent algebraic substitute is assumed."
tags:
  - unitary-shimura
  - abptv
---

# Harish-Chandra modules for a real Lie group and a compact group

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 5.5](https://doi.org/10.1090/S0894-0347-06-00530-3) and its following discussion, p. 718; [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 738. These passages use the representation-theoretic setting supported by Harish-Chandra modules. ABPTV does not define the full module conditions here. The separate standard source is [MIT 18.757, Lecture 5, Definition 5.7, p. 30](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec05.pdf); the compact covering group and its actual differential are retained explicitly.

Let $G$ be a finite-dimensional real Lie group, let $K$ be a compact
finite-dimensional real Lie group, and let $i:K\to G$ be a smooth homomorphism
with finite kernel. This includes both compact subgroup inclusions and the
compact covering groups occurring in ABPTV.
Write $\mathfrak g_0=\operatorname{Lie}(G)$ and
$\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0$.
Both real Lie algebras are the tangent spaces at the corresponding identity
elements with their usual Lie brackets.

**Definition.** A **Harish-Chandra module** for $(G,K,i)$ is a complex vector
space $V$ with a complex representation $\rho$ of $K$ and a complex Lie algebra
homomorphism $\sigma:\mathfrak g\to\operatorname{End}_{\mathbb C}(V)$ such that:

1. The action $\rho$ is smooth, locally finite, and admissible in the sense
   of [[node:unitary_shimura.smooth_locally_finite|smooth compact actions]].
2. For every finite-dimensional invariant subspace with smooth restricted
   action, every $v$ in that subspace, and every
   $X\in\operatorname{Lie}(K)$, the derivative at the identity of
   $k\mapsto\rho(k)v$ is $\sigma(1\otimes di(X))v$.
3. For every $k\in K$, $X\in\mathfrak g$, and $v\in V$,
   $$
   \rho(k)\sigma(X)v
   =\sigma((\operatorname{id}_{\mathbb C}\otimes\operatorname{Ad}(i(k)))X)\rho(k)v.
   $$
   Here $di$ is the derivative of $i$ at the identity and
   $\operatorname{Ad}(i(k))$ is the derivative at the identity of conjugation
   by $i(k)$.
4. The module $V$ is finitely generated over the ordinary universal
   enveloping algebra $U(\mathfrak g)$, acting through the extension of
   $\sigma$ supplied by its universal property.

This definition retains smoothness, the actual compact differential,
covariance, admissibility, and enveloping-algebra finite generation.

For a complex Lie algebra action $\sigma$ of
$\mathbb C\otimes_{\mathbb R}\mathfrak g_0$, its underlying real Lie action is
$$
\sigma_{\mathbb R}(X)=\sigma(1\otimes X)
\qquad(X\in\mathfrak g_0).
$$
The tensor-product bracket and the Lie-homomorphism property of $\sigma$
show that $\sigma_{\mathbb R}$ is a real Lie algebra homomorphism.
Consequently the existing definitions of
[[node:unitary_shimura.invariant_hermitian_forms|invariant Hermitian forms and unitarizability]]
apply directly to $(\rho,\sigma_{\mathbb R})$.
