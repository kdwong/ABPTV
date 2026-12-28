---
id: unitary_shimura.invariant_hermitian_forms
title: "Invariant Hermitian forms and unitarizability of specified actions"
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantHermitianForms
    - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantFormEquivalence
  declarations:
    - Langlands.RealCoveringGroups.IsInvariantHermitianForm
    - Langlands.RealCoveringGroups.IsUnitarizable
    - Langlands.RealCoveringGroups.isUnitarizable_iff
    - Langlands.RealCoveringGroups.isUnitarizable_iff_of_intertwining_equiv
    - Langlands.RealCoveringGroups.isUnitarizable_comp_lieHom_iff_of_surjective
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

Let $`K`$ be a group, let $`\mathfrak l`$ be a real Lie algebra, and let $`V`$
be a complex vector space. Suppose that $`\rho`$ is a complex representation
of $`K`$ on $`V`$ and that $`\sigma:\mathfrak l\to\mathrm{End}_{\mathbb C}(V)`$
is a real Lie algebra homomorphism.

**Definition.** A sesquilinear form $`h:V\times V\to\mathbb C`$ is
conjugate linear in the first variable and linear in the second variable.
It is **Hermitian** if $`h(w,v)=\overline{h(v,w)}`$ for all $`v,w\in V`$.
It is **invariant** under the specified actions if it is Hermitian and

$$
h(\rho(k)v,\rho(k)w)=h(v,w),\qquad
h(\sigma(X)v,w)+h(v,\sigma(X)w)=0
$$

for every $`k\in K`$, $`X\in\mathfrak l`$, and $`v,w\in V`$.

**Definition.** The specified actions are **unitarizable** if they admit
an invariant positive definite Hermitian form. Positive definiteness means
$`\mathrm{Re}h(v,v)>0`$ for every nonzero $`v\in V`$.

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
translate. The second follows from conjugate linearity and $`\overline{-1}=-1`$.

These definitions apply to the actions on a Harish-Chandra module once
that module and its compatibility properties have been constructed.
They do not define a Harish-Chandra module from arbitrary actions.

**Proposition.** Let $`W`$ be a complex vector space with a
representation $`\pi`$ of $`K`$ and a real Lie algebra
homomorphism $`\tau:\mathfrak l\to\mathrm{End}_{\mathbb C}(W)`$.
Suppose that $`e:V\to W`$ is a complex-linear isomorphism and
that

$$
e\rho(k)=\pi(k)e,\qquad e\sigma(X)=\tau(X)e
\quad(k\in K,\space X\in\mathfrak l).
$$

The actions $`(\rho,\sigma)`$ are unitarizable if and only if
$`(\pi,\tau)`$ are unitarizable.

**Proof.** If $`h`$ is a positive definite invariant Hermitian
form on $`W`$, define $`e^*h(v,w)=h(e(v),e(w))`$. This form
is Hermitian and positive definite because $`e`$ is a linear
isomorphism. Substitution of the two intertwining identities into
the group and infinitesimal invariance equations proves invariance
of $`e^*h`$. Apply the same argument to $`e^{-1}`$ for the
converse. $`\square`$

**Proposition.** Let $`f:\mathfrak l'\to\mathfrak l`$ be a surjective
homomorphism of real Lie algebras. Retain the representation $`\rho`$ of
$`K`$ and the action $`\sigma`$ of $`\mathfrak l`$ on $`V`$.
Then $`(\rho,\sigma\circ f)`$ is unitarizable if and only if
$`(\rho,\sigma)`$ is unitarizable.

**Proof.** The compact invariance condition is unchanged. If a Hermitian
form is infinitesimally invariant under $`\sigma`$, substitution of
$`f(X')`$ gives invariance under $`\sigma\circ f`$. Conversely, every
$`X\in\mathfrak l`$ has the form $`f(X')`$, so invariance under
$`\sigma\circ f`$ gives the infinitesimal invariance equation for every
$`X`$. The same positive definite Hermitian forms therefore serve in
both assertions. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/02_invariant_forms/invariant_hermitian_forms.md) includes supplementary proofs for this entry.
