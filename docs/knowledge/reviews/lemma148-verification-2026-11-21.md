# ABPTV Lemma 14.8

> **Superseded status and hypotheses.** This historical report records earlier conditional checks. Its claims of completion under the agreed admissions, and any independent admission of (13.9) or the original rank-one comparison, are withdrawn. The current metaplectic and theta conclusions are certified by the 22 November reports; the original all-type spherical and orthogonal arguments retain their separately stated unfinished status.


The final focused verification succeeded on 21 November 2026. The permanent
sources are `MetaplecticReflectionBound.lean` and
`MetaplecticCoordinateBounds.lean`, with the direct original-principal-series
application in `MetaplecticPrincipalSeriesBound.lean`, in
`lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/`.
The initial reflection-deduction source digests, commands, and eleven axiom reports are retained in
`lemma148-verification-2026-11-21.json`. Every report contains only
`propext`, `Classical.choice`, and `Quot.sound`.

## Mathematical scope

The original distinguished compact and real Lie algebra actions are prescribed.
The unitarity condition is the existing `IsUnitarizable` condition for those
actions. The real factor and its inherited coordinates are supplied by the
Section 8 implication. No coordinate inequality is assumed in that implication.
The type-B base and its actual coroot pairings are constructed from the
coordinate root set, including rank one.

The prescribed petite multiplicity is identified with the complexified
reflection representation, with Weyl equivariance as in Lemma 12.5. This
representation identification is an explicit prerequisite of the deduction;
its existence for arbitrary independently chosen actions is not asserted.
Orthonormal coordinates are constructed from its given positive definite
inner product. No isometric identification is assumed.

The original simple-operator identity is the precise comparison supplied by
Lemma 13.7 and Corollary 13.19 at nonnegative real arguments. The normalized
long-form criterion of Theorem 13.10, Hermitian identity (13.9), factorization
(13.12), and Section 8 implication (8.3)(a)--(b) remain explicit hypotheses.
No additional global axiom is introduced. Theorem 14.2 and Fact 0(b) do not
occur in the proof.

The proof applies `original_long_form_fpp_obstruction`, the same verified
reflection obstruction used for Lemma 14.6. It proves both strict coordinate
obstructions and the weak bound on the largest real coordinate. Both
pseudospherical signs satisfy the same statement with their respective
prescribed reflection identifications. The original parameter may have
nonreal coordinates. The proof does not replace the original representation
by a matrix unitarity condition. For a Hermitian form, failure of
nonnegativity gives a strictly negative real value; singular long operators
are therefore included.

## Review

The statement and proof were compared with ABPTV, pages 746--747. The
prescribed representation comparisons, ordinary denominator domain, actual
simple-coroot normalization, strict inequalities, weak endpoint, and both
signs are retained explicitly. No new mathematical definition is introduced.
The two permanent sources are included through the default project imports.
The five principal declarations have matching mathematical references.

The design review found the same fifty pre-existing findings in untouched
published sources and no finding in either new source. Verification of the
whole project and publication are recorded separately; the focused result
does not itself assert their completion.

The final original-principal-series application states the conclusion directly
on the existing normalized induced representation and its differentiated
Lie action. Its two groups are the prescribed connected symplectic double
covers with covering-map hypotheses and genuine inducing types. Its real
operator space is the actual compact multiplicity. Both the nonunitarity
assertion and weak endpoint passed their focused checks with standard
axioms only. Their subsequent combined verification is retained separately
in `lemma148-original-verification-2026-11-21.json`.
