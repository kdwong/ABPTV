---
id: unitary_shimura.prescribed_highest_weight_level_comparison
title: Prescribed highest weights under actual adjoint comparison
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.prescribed_compact_highest_weight_bounds
  - unitary_shimura.finite_representation_cartan_weights
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedHighestWeightLevelComparison
  declarations:
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_prescribed_highestWeight_of_adjoint_comparisons
verification: {}
---

# Prescribed highest weights under actual adjoint comparison

Let $`K`$ be a connected compact Lie group, let $`\mathfrak t`$ be its
prescribed Cartan subalgebra, and let $`D\subset i\mathfrak t`$ be
finite, stable under negation and under its actual compact normalizer.
Let $`\gamma_j:\mathbb R\to K`$ be smooth homomorphisms of period
$`4\pi`$, and put $`Z_j=\gamma_j'(0)`$. Let $`\rho`$ be a smooth
irreducible finite-dimensional complex representation. Assume that the
compact Lie algebra has the fixed-algebra realization required for the
prescribed compact highest-weight bounds.

**Proposition.** Suppose that every $`iZ_j`$ is adjoint-conjugate, up to
sign, to an element of $`D`$, and that every element of $`D`$ is
adjoint-conjugate, up to sign, to some $`iZ_j`$. Fix any usual highest
weight $`\lambda`$ for the prescribed positive compact roots. For every
$`k\geq0`$, the actual spectral level is at most $`k`$ if and only if
$`\lambda(X)\leq k`$ for all $`X\in D`$. Furthermore,
$`\lambda(X)\in\tfrac12\mathbb Z`$ for all $`X\in D`$.

**Proof.** The two adjoint comparisons identify the actual spectral
bound with the norm bound on every ordinary weight evaluated on $`D`$.
The converse comparison and the period $`4\pi`$ imply that each such
weight evaluation is half-integral, hence real. The prescribed compact
highest-weight bound therefore identifies these weight norm bounds with
the stated highest-weight inequalities. The highest weight is itself
an ordinary weight, so its values satisfy the same half-integrality
assertion. $`\square`$

**Scope.** The comparison assumes the stated adjoint relations for the
tested coroots. Their verification for the prescribed group is a separate step.
