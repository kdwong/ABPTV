---
id: unitary_shimura.classical_real_inclusion
title: The Classical Complementary-Series Inclusion at Real Parameters
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.real_classical_injection
- unitary_shimura.spherical_unitarity_detection
- unitary_shimura.petite_type_sets
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalComplementaryInclusion
  declarations:
  - Langlands.RealCoveringGroups.theorem1324
  - Langlands.RealCoveringGroups.theorem1324_unitarizable
  - Langlands.RealCoveringGroups.theorem1324_injOn
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Theorem 13.24 and the paragraph preceding Proposition 13.21, p. 741
generality:
  reviewed: true
  prompt: "Does this deduction retain the real-parameter restriction, the admitted detection theorem, and the prerequisite statements of Corollary 13.22?"
  verdict: "Yes. The original principal-series constituents and every real parameter occur literally. Theorem 13.23 is the explicit admitted hypothesis h13_23; hreal13_10 and hreal13_21 are inherited unchanged from Corollary 13.22."
tags:
- unitary-shimura
- abptv
---

# The Classical Complementary-Series Inclusion at Real Parameters

**Source.** ABPTV, [Theorem 13.24](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 741. The paragraph preceding
[Proposition 13.21](https://doi.org/10.1090/S0894-0347-06-00530-3) restricts consideration to real infinitesimal characters.

Let \(G\) be a classical split group in the setting of
[[result:7.1]], let \(\widetilde G\to G\) be its prescribed connected
double cover, and fix the genuine pseudospherical inducing representation
\(\widetilde\delta\). Let \(G^{\ell}\) be the associated linear group
and \(D=d\Psi:\mathfrak a^{\ell}\to\mathfrak a\) its real Cartan
comparison. Put \(\Phi(\nu)=\nu\circ D\). The complementary series
is the set of parameters for which the original distinguished
principal-series constituent is unitarizable. Let \(S\) and
\(S^{\ell}\) denote the real parameter domains, considered inside the
complex-valued real-linear duals. Thus \(\nu\in S\) means
\(\operatorname{Im}\nu(x)=0\) for every \(x\in\mathfrak a\).

**Admitted prerequisite.** Theorem [[result:13.23]] is assumed, as
explicitly requested on 20 November 2026. Its proof is not asserted.
The formal deduction uses the named hypothesis `h13_23`, with the
existing `DetectsSphericalUnitarity` predicate. The normalized-Hermitian
existence comparison and [Proposition 13.21](https://doi.org/10.1090/S0894-0347-06-00530-3) retain the exact explicit
hypotheses used in the verified [[result:13.22]].

**Theorem (13.24, relative to these prerequisite statements).** One has
\[
\Phi\bigl(\operatorname{CS}(\widetilde\delta,\widetilde G)\cap S\bigr)
\subseteq \operatorname{CS}(G^{\ell})\cap S^{\ell}.
\]
The parameter comparison is injective on this complementary series.

**Proof.** Lemma [[result:10.9]] and Proposition [[result:12.11]] identify
the two petite Weyl constituent sets. This supplies the constituent-set
hypothesis in [Proposition 13.21](https://doi.org/10.1090/S0894-0347-06-00530-3) and [[node:unitary_shimura.real_classical_injection|Corollary 13.22]]. The associated
linear group is classical, so the admitted [[node:unitary_shimura.spherical_unitarity_detection|Theorem 13.23]] supplies the
linear spherical detection hypothesis. Apply the forward implication
of [[node:unitary_shimura.real_classical_injection|Corollary 13.22]]. It gives the displayed inclusion, including
reducibility parameters. No detection assertion for the covering group
is needed.

For injectivity, suppose \(\nu\circ D=\eta\circ D\). Given
\(x\in\mathfrak a\), choose \(y\in\mathfrak a^{\ell}\) with
\(Dy=x\). Evaluation at \(y\) gives \(\nu(x)=\eta(x)\).
Thus \(\nu=\eta\). \(\square\)

### Formal scope

`theorem1324` directly applies the verified `corollary1322_real`.
`theorem1324_unitarizable` states its pointwise implication for the
original constituents, and `theorem1324_injOn` proves injectivity on
the real complementary series. The hypotheses `hreal13_10` and
`hreal13_21` are retained verbatim from [[node:unitary_shimura.real_classical_injection|Corollary 13.22]]; this deduction
does not remove those inherited hypotheses or verify their proofs.
[[node:unitary_shimura.spherical_unitarity_detection|Theorem 13.23]] is admitted as a named hypothesis, not claimed as proved.

The first complete draft is preserved in `lean/tmp/theorem1324/draft/`.
The mathematical proof is `lean/tmp/theorem1324/proof.md`.

The unrestricted complex-parameter statement of [Theorem 1.4](https://doi.org/10.1090/S0894-0347-06-00530-3) remains
the separate [[node:unitary_shimura.classical_injection|classical
injection]]; its proof additionally requires [Proposition 8.1](https://doi.org/10.1090/S0894-0347-06-00530-3).


### Verification

The exact library declaration and the complete assembled proof passed
Lean 4.33.0. All three transitive-axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. The admission of [[node:unitary_shimura.spherical_unitarity_detection|Theorem 13.23]] is
an explicit theorem hypothesis; no proof of it is asserted. The sources
inherited from the verification of [[node:unitary_shimura.real_classical_injection|Corollary 13.22]] are unchanged.
The exact checks and source hashes are recorded in
`lean/tmp/theorem1324/verification.json`. No whole-project build is asserted.
