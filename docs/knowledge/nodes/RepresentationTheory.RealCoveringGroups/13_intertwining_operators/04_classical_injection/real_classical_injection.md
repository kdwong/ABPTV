---
id: unitary_shimura.real_classical_injection
title: Both Complementary-Series Inclusions at Real Parameters
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.associated_linear_group
- unitary_shimura.distinguished_unitarity_criterion
- unitary_shimura.petite_positivity_transfer
- unitary_shimura.unitarity_detection
- unitary_shimura.distinguished_constituent_actions
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteUnitarityTransfer
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.ChosenConstituentUnitarity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalComplementaryInclusion
  declarations:
  - Langlands.RealCoveringGroups.unitarizable_of_petite_positivity_transfer
  - Langlands.RealCoveringGroups.parameterComparison_injective
  - Langlands.RealCoveringGroups.parameterComparison_image_real
  - Langlands.RealCoveringGroups.corollary1322
  - Langlands.RealCoveringGroups.corollary1322_eq_of_both_detect
  - Langlands.RealCoveringGroups.corollary1322_real
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Corollary 13.22 and Theorem 13.24, p. 741
generality:
  reviewed: true
  prompt: "Are both directions of Corollary 13.22 retained, with the real domain and unverified prerequisite statements explicit?"
  verdict: "Both inclusions are formalized on the original normalized principal series. The normalized-Hermitian existence comparison from Theorem 13.10 and Proposition 13.21 are explicit hypotheses. The covering and linear detection hypotheses are independent. No complex-parameter extension or proof of the prerequisite statements is asserted."
tags:
- unitary-shimura
- abptv
---

# Both Complementary-Series Inclusions at Real Parameters

**Source.** ABPTV, [Corollary 13.22](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 741. The paragraph preceding
[[node:unitary_shimura.petite_positivity_transfer|Proposition 13.21]] restricts this comparison to real infinitesimal characters.

Let \(D:\mathfrak a^{\ell}\to\mathfrak a\) be the specified real Cartan
isomorphism and put \(\Phi(\nu)=\nu\circ D\). Let
\(\operatorname{CS}\) and \(\operatorname{CS}^{\ell}\) be the
complementary series of the original covering distinguished constituent
and the original linear spherical constituent. Write \(S\) and
\(S^{\ell}\) for their real parameter spaces, considered as subsets of
the corresponding complex-valued real-linear duals. Thus
\(\nu\in S\) means \(\operatorname{Im}\nu(x)=0\) for every
\(x\in\mathfrak a\). Since \(D\) is an isomorphism,
\(\Phi(S)=S^{\ell}\).

**Prerequisite statements.** Assume the normalized-Hermitian existence
comparison supplied by [[result:13.10]] and the parameter comparison:
the corresponding constituents admit normalized invariant Hermitian
forms simultaneously. Assume also [[result:13.21]], under its stated
equality of petite Weyl constituent sets. Thus every pair of normalized
forms on corresponding constituents is nonnegative on the two petite
compact families simultaneously. These two statements are explicit
hypotheses; their proofs need not be verified to verify the corollary
relative to them.

**Corollary (13.22).** If the linear petite compact family detects
spherical unitarity, then
\[
\Phi(\operatorname{CS}\cap S)\subseteq
\operatorname{CS}^{\ell}\cap S^{\ell}.
\]
If the covering petite compact family detects unitarity for the fixed
genuine pseudospherical inducing type, then
\[
\operatorname{CS}^{\ell}\cap S^{\ell}\subseteq
\Phi(\operatorname{CS}\cap S).
\]
If both detection hypotheses hold, these sets are equal. The map
\(\Phi\) is injective.

**Proof.** A positive definite invariant form on a unitarizable
constituent is nondegenerate, normalized, and nonnegative on every
compact isotypic subspace. The normalized-Hermitian existence comparison
supplies a normalized invariant form on the corresponding constituent.
[[node:unitary_shimura.petite_positivity_transfer|Proposition 13.21]] transfers nonnegativity to its petite family. Detection
on that side proves unitarizability. Apply this argument first from the
covering group to the linear group and then in the opposite direction,
using the reverse implication of [[node:unitary_shimura.petite_positivity_transfer|Proposition 13.21]]. The two inclusions
give equality when both families detect unitarity. Surjectivity of \(D\)
implies injectivity of \(\Phi\). Finally, the inverse comparison is
\(\eta\mapsto\eta\circ D^{-1}\), which preserves real-valued
functionals. \(\square\)

### Formal scope

`corollary1322` proves both inclusions on any specified domain where
the two prerequisite statements hold. `corollary1322_real` specializes
to the entire real domain. `corollary1322_eq_of_both_detect` proves
equality and injectivity. The detection hypotheses are the existing
`DetectsUnitarity` and `DetectsSphericalUnitarity` predicates, applied
to the original normalized principal series and its existing distinguished
ordinary quotient. The complementary-series sets are the existing
`distinguishedComplementarySeries`, rather than newly defined sets.

The first complete draft is retained in `lean/tmp/cor1322/draft/`.
The complete proof is `lean/tmp/cor1322/Complete.lean`, and the detailed
mathematical proof is `lean/tmp/cor1322/proof.md`. The complete proof and
all three contributing sources passed Lean 4.33.0. All nine transitive-axiom
reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
The prerequisite statements remain explicit hypotheses, as requested;
no verification of [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) or [[node:unitary_shimura.petite_positivity_transfer|Proposition 13.21]] is asserted here.
The exact sources and successful checks are recorded in
`lean/tmp/cor1322/verification.json` and the review
`docs/knowledge/reviews/corollary-13-22-verification-2026-11-20.md`.
The classical application also requires the
constituent classification and [Theorem 13.23](https://doi.org/10.1090/S0894-0347-06-00530-3); unrestricted complex
parameters require the separate reduction of [Proposition 8.1](https://doi.org/10.1090/S0894-0347-06-00530-3).
