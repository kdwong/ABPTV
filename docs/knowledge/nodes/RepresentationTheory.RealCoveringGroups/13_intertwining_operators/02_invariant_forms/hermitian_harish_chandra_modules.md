---
id: unitary_shimura.hermitian_harish_chandra_modules
title: Hermitian and unitarizable Harish-Chandra modules
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.harish_chandra_modules
- unitary_shimura.invariant_hermitian_forms
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  prompt: Are the full Harish-Chandra conditions retained and is nondegeneracy distinguished
    from positivity?
  verdict: The predicates combine the full existing Harish-Chandra condition with
    the existing actual real Lie action and invariant sesquilinear form. Nondegeneracy
    and positive definiteness are separate conditions.
tags:
- hermitian-modules
- harish-chandra-modules
- unitarizability
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.HermitianHarishChandraModules
  declarations:
  - Langlands.RealCoveringGroups.nondegenerate_of_re_pos
  - Langlands.RealCoveringGroups.IsHermitianHarishChandraModule
  - Langlands.RealCoveringGroups.IsUnitarizableHarishChandraModule
  - Langlands.RealCoveringGroups.IsHermitianHarishChandraModule.isHarishChandraModule
  - Langlands.RealCoveringGroups.IsHermitianHarishChandraModule.isInvariantHermitianForm
  - Langlands.RealCoveringGroups.IsHermitianHarishChandraModule.nondegenerate
  - Langlands.RealCoveringGroups.isUnitarizableHarishChandraModule_iff
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Theorem 13.10 and Definition 13.11, p. 738
---

# Hermitian and unitarizable Harish-Chandra modules

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) and [Definition 13.11](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 738. These passages concern invariant Hermitian forms and unitarity. The module-level definitions and positive-definiteness equivalence below are standard foundations for those passages, not separately numbered ABPTV assertions. A unitary globalization theorem is not included.

Let $G$ be a finite-dimensional real Lie group, let $K$ be a compact real
Lie group, and let $i:K\to G$ be a smooth homomorphism with finite kernel.
Write $\mathfrak g_0=\operatorname{Lie}(G)$ and
$\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0$.
Let $V$ be a complex vector space with the specified actions
$\rho:K\to\operatorname{GL}(V)$ and $\sigma:\mathfrak g\to\operatorname{End}_{\mathbb C}(V)$.
The underlying real Lie action is $X\mapsto\sigma(1\otimes X)$.

**Definition.** A specified conjugate-first sesquilinear form $h$ makes
these actions a **Hermitian Harish-Chandra module** if they satisfy the
full [[node:unitary_shimura.harish_chandra_modules|Harish-Chandra condition]],
$h$ is an [[node:unitary_shimura.invariant_hermitian_forms|invariant Hermitian form]],
and $h$ is nondegenerate. Nondegeneracy means that
$$
\bigl(\forall w\in V,\ h(v,w)=0\bigr)\Longrightarrow v=0,
\qquad
\bigl(\forall v\in V,\ h(v,w)=0\bigr)\Longrightarrow w=0.
$$

**Definition.** The actions form a **unitarizable Harish-Chandra module**
if they satisfy the full Harish-Chandra condition and the existing
unitarizability condition for the compact and real Lie actions.

**Proposition.** The actions form a unitarizable Harish-Chandra module if
and only if there exists a form $h$ making them a Hermitian Harish-Chandra
module and satisfying
$$
\operatorname{Re}h(v,v)>0\qquad\text{for every nonzero }v\in V.
$$

**Proof.** Use the positive-definite-form characterization of the existing
unitarizability condition. Such a form is nondegenerate: a vector in either
radical has zero value on its diagonal, so positive definiteness forces
that vector to vanish. Conversely, the displayed positive definite form
and its invariance give the existing unitarizability condition. The
Harish-Chandra hypotheses are retained in both directions. $\square$

No unitary globalization theorem is part of these definitions.
