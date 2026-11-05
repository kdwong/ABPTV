---
id: unitary_shimura.compact_type_level
title: Spectral level of compact types
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.compact_representation_differential
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 4.9(2), p. 711
generality:
  reviewed: true
  prompt: Are the actual maps and the stated assumptions retained without asserting unproved geometric comparisons?
  verdict: The statement is restricted to its explicit conditional scope; existence, integration and period assertions are not inferred.
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel
  declarations:
  - Langlands.RealCoveringGroups.HasRepresentationLevelAtMost
  - Langlands.RealCoveringGroups.HasRepresentationLevelAtMost.mono
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_of_equiv
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_of_sign
  - Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost
  - Langlands.RealCoveringGroups.hasCompactTypeLevelAtMost_mk
  - Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost.mono
  - Langlands.RealCoveringGroups.hasCompactTypeLevelAtMost_iff_of_sign
  - Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost.one_of_half
  - Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost.two_of_one
---

# Spectral level of compact types

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 4.9(2)](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 711. This is the paper's spectral-level definition, stated first for a specified family of compact tangent vectors and then applied to the normalized root generators. The passage to isomorphism classes is auxiliary.

Let $K$ be a compact real Lie group, let $\mathcal T(K)$ be the existing set of isomorphism classes of smooth irreducible finite-dimensional complex representations, and let $(Z_\alpha)_{\alpha\in I}$ be a specified family in its actual tangent Lie algebra.

**Definition.** A representative $\mu$ has **level at most $c$ relative to this family** if $c\geq0$ and every $\gamma\in\mathbb C$ that is an eigenvalue of the actual operator $d\mu(iZ_\alpha)$ satisfies $\lvert\gamma\rvert\leq c$, for every $\alpha\in I$.

**Proposition.** This condition is invariant under isomorphism and therefore defines a predicate on $\mathcal T(K)$. It is monotone in $c$. It is unchanged when any of the vectors $Z_\alpha$ is independently replaced by its negative.

**Proof.** The actual differential intertwines under the same equivalence, so transporting a nonzero eigenvector preserves its eigenvalue. Negating a root vector negates its imaginary differential and all its eigenvalues, preserving their absolute values. Monotonicity follows from transitivity of the real order. $\square$

The ABPTV bounds $1/2$, $1$, and $2$ are applied to the normalized actual root-rotation family in the pseudospherical-type definition, not to an unrelated family of endomorphisms.
