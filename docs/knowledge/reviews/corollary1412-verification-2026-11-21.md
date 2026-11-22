# ABPTV Corollary 14.12

> **Superseded status and hypotheses.** This historical report records earlier conditional checks. Its claims of completion under the agreed admissions, and any independent admission of (13.9) or the original rank-one comparison, are withdrawn. The current metaplectic and theta conclusions are certified by the 22 November reports; the original all-type spherical and orthogonal arguments retain their separately stated unfinished status.


The focused proof and combined verification succeeded on 21 November 2026,
after completion of the final verification of Lemma 14.8. The declaration
`Langlands.RealCoveringGroups.corollary1412` is in
`lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MetaplecticUnitarityDetection.lean`.
Its source digest and nine axiom reports are retained in
`corollary1412-verification-2026-11-21.json`. All reports contain only
`propext`, `Classical.choice`, and `Quot.sound`.

## Statement and prerequisites

The conclusion is the equivalence between unitarizability of the original
metaplectic constituent and nonnegativity of its prescribed normalized
Hermitian form on the selected original compact isotypic subspaces. The
selected family is the petite family used in Theorem 13.24; its ordinary
counterpart is the full spherical petite family of Theorem 13.23.

The two original distinguished representatives are identified with the
supplied isomorphism-class families of Theorem 14.2. Their original compact
actions, complexified Lie actions, underlying real Lie actions, and forms
are retained. The normalized partner form and original multiplicity
comparisons are supplied as in Section 13. The conclusion has precisely the
common parameter domain of those comparisons. No extension of a real
comparison to an unprovided complex-parameter comparison is asserted.

The proof invokes the existing declarations `petite_positivity_transfer`
and `theorem142_unitarizable`. It does not assume their conclusions as new
hypotheses. The hypotheses of the positivity theorem retain the coroot
comparison, ordinary-operator identities, continuity at ordinary values,
symmetry, original-form identifications, and equality of irreducible Weyl
supports. Multiplicities need not agree, and zero eigenvalues are allowed.

Theorem 13.10 supplies the necessary nonnegativity of a normalized unitary
form. Theorem 13.23 is admitted on the full spherical petite family. The
existing factorization and theta admissions remain explicit, including
Facts 1--2, induction, stable-range unitarity, low-rank classification,
joint harmonics, and the infinitesimal-character comparison. No detection
assertion for the selected metaplectic family is assumed.

The coordinate-bound arguments remain explicit in the general deduction.
Following verification of Lemmas 14.6 and 14.8, Facts 0(a) and 0(b) are
recorded as proved prerequisites under those lemmas' stated hypotheses,
rather than independent admitted results.

## Verification and review

The new source passed its focused check. A subsequent combined check
included all five declarations for Lemma 14.8, Corollary 14.12, Proposition
13.21, and the pointwise Theorem 14.2. Their axiom reports contain only the
standard logical axioms. The prerequisite sources were compared with their
previous successful verification digests and were unchanged.

The mathematical statement and proof were compared with ABPTV, Definition
13.11 and Corollary 14.12. The review checked the original normalized forms,
full spherical family, selected metaplectic family, actual isotypic
subspaces, parameter domain, and every retained admission. There is no new
mathematical definition. The declaration has a matching mathematical
reference and is included through the default project imports.

Design lint reports the same fifty pre-existing findings in untouched
sources and none in the new source. Harmless unused-section-variable
warnings remain. Whole-project and publication checks are recorded
separately; the focused result does not certify those actions.
