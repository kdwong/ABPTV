---
id: unitary_shimura.invariant_hermitian_forms
title: "Invariant Hermitian forms and unitarizability of specified actions"
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
  declarations:
    - Langlands.RealCoveringGroups.IsInvariantHermitianForm
    - Langlands.RealCoveringGroups.IsUnitarizable
    - Langlands.RealCoveringGroups.group_invariant_iff_isAdjointPair
    - Langlands.RealCoveringGroups.infinitesimal_invariant_iff_isAdjointPair
    - Langlands.RealCoveringGroups.isInvariantHermitianForm_iff
    - Langlands.RealCoveringGroups.isUnitarizable_iff
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Discussion of invariant forms preceding Theorem 13.10, and Theorem 13.10,
      p. 738
generality:
  reviewed: true
  prompt: "Does this definition silently assert that arbitrary algebraic actions form a Harish-Chandra module?"
  verdict: "No. The group and real Lie-algebra actions are given explicitly. Smoothness, their differential compatibility, admissibility, and finite generation remain separate requirements for Harish-Chandra modules."
tags:
  - unitary-shimura
  - abptv
---

# Invariant Hermitian forms and unitarizability of specified actions

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Discussion of invariant forms preceding [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3), and [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 738. The paper uses invariant Hermitian forms to characterize unitarity. This entry gives the standard invariance and positivity definitions for the specified compact and real Lie algebra actions; it is auxiliary background rather than a numbered ABPTV definition.

Let $K$ be a group, let $\mathfrak l$ be a real Lie algebra, and let $V$
be a complex vector space. Suppose that $\rho$ is a complex representation
of $K$ on $V$ and that $\sigma:\mathfrak l\to\operatorname{End}_{\mathbb C}(V)$
is a real Lie algebra homomorphism.

**Definition.** A sesquilinear form $h:V\times V\to\mathbb C$ is
conjugate linear in the first variable and linear in the second variable.
It is **Hermitian** if $h(w,v)=\overline{h(v,w)}$ for all $v,w\in V$.
It is **invariant** under the specified actions if it is Hermitian and
$$
h(\rho(k)v,\rho(k)w)=h(v,w),\qquad
h(\sigma(X)v,w)+h(v,\sigma(X)w)=0
$$
for every $k\in K$, $X\in\mathfrak l$, and $v,w\in V$.

**Definition.** The specified actions are **unitarizable** if they admit
an invariant positive definite Hermitian form. Positive definiteness means
$\operatorname{Re}h(v,v)>0$ for every nonzero $v\in V$.

For comparison with adjoint operators, the group invariance condition is
equivalent to
$$
h(v,\rho(k)w)=h(\rho(k^{-1})v,w),
$$
and the infinitesimal condition is equivalent to
$$
h(v,\sigma(X)w)=h(-\sigma(X)v,w).
$$
The first equivalence follows by replacing one variable by its inverse
translate. The second follows from conjugate linearity and $\overline{-1}=-1$.

These definitions apply to the actions on a Harish-Chandra module once
that module and its compatibility properties have been constructed.
They do not define a Harish-Chandra module from arbitrary actions.
