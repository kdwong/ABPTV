# Review: actual normalizer weights and highest-weight bounds

The complete highest-weight level characterization remains staged.
The original theorem and written proof are unchanged, as checked
against the saved original body. Eight new principal declarations
establish the assertions below under their explicit hypotheses.

## Mathematical scope

`CartanWeightConjugacy.lean` proves the exact image equality for ordinary
weight spaces under the original smooth representation. The map on
the given Cartan is the restriction of the original complexified
adjoint equivalence, constructed by `LieEquiv.ofSubalgebras`. Its inverse
acts on weights by composition. The proof uses the actual adjoint
differential identity and the inverse original group element. Nonzero
weight spaces and their evaluations are consequently preserved.

`FiniteOrbitDominance.lean` maximizes a real linear functional on the
actual orbit, a nonempty subset of the finite original tested set.
For every negative root evaluation, the represented reflection gives
a strict increase. The group itself need not be finite. The reflection
formula is required only on the tested invariant set.

`CartanNormalizerAction.lean` constructs the homomorphism from the
original normalizing subgroup to the existing linear automorphism group
of the Cartan. Its values are the restricted actual complexified adjoint
maps. The identity and multiplication laws are proved from conjugation.
Its induced action gives dominant directions under the reflection and
positive-functional hypotheses. The weight-space theorem then gives a
dominant representative preserving every actual ordinary weight
evaluation.

The reflection formula is imposed only on the finite tested directions.
In the compact application these lie in the real space consisting of
imaginary multiples of compact Cartan vectors. A formula with real-part
root coefficients must not be imposed on the whole complexified Cartan.

`NormalizerHighestWeightBounds.lean` combines the preceding actual
normalizer results with the established highest-weight subtraction
property and real evaluations on the tested directions. The positive
additive monoid has nonnegative real evaluation at the dominant
representative. Negation supplies the lower bound, and real-valuedness
identifies the complex norm with the absolute value of the real part.
Thus no independent dominant-direction or weight-invariance witness
is assumed in this highest-weight comparison.

The original compact-root reflection representatives, the positive
functional, preservation of the prescribed Cartan, and invariance of
the tested coroot set remain geometric obligations. In unequal rank,
the roots of the compact Lie algebra and the compact imaginary roots
of the full ambient fundamental Cartan are distinct sets. The existing
ambient compact-imaginary reflection theorem does not discharge every
compact-root reflection required here.

The prescribed maximal-torus and positive-system identifications,
the original root-system recognition and canonical forms, the
componentwise reductive reduction, and the application to the original
covering constituent remain necessary for the complete theorem.

## Verification

All four new sources passed fresh isolated source checks. The completed
local diagnostics are retained in
`tmp/highest-weight-normalizer-lsp-final-20261107.json`, with versions
2, 1, 2, and 3 respectively having no errors or warnings and no remaining
processing. The finite-orbit source was checked again after strengthening
the statement to require the reflection formula only on the tested set.

The report `tmp/highest-weight-normalizer-axioms-20261107.log` checks
all eight new principal declarations and twenty earlier declarations.
All twenty-eight use only `propext`, `Classical.choice`, and `Quot.sound`.
The sources contain no proof placeholders or new axioms and every
source line has at most 100 characters.

The knowledge check reports zero errors and 28 warnings. The
final reverse-reference check reports 1780 aligned declarations, 76
Markdown-only entries, six Lean-only declarations, and zero
cross-mismatches. The earlier check reported 1770 aligned declarations
and sixteen Lean-only declarations; concurrent unrelated admission
accounts for the ten-declaration change. None of the remaining
Lean-only warnings concerns the four newly admitted nodes.

The fresh final preview is
`tmp/highest-weight-normalizer-preview-r2-20261107`. The actual weight
transport, finite-orbit dominance, normalizer action, highest-weight
bounds, and full staged theorem pages contain respectively 26, 26, 41,
31, and 317 rendered mathematical expressions, with zero rendering
errors and no reported issues. The four new pages were inspected
visually, including the exact weight-space image equality, the
reflection formula restricted to the tested set, the explicit index
set, and both directions of the highest-weight norm equivalence.
No page contains an unresolved node reference. The report is
`tmp/highest-weight-normalizer-render-20261107.json`.

All earlier Lean sources and objects in the preceding compact-root
manifest retain their hashes except the umbrella's authorized import
additions. The final verification manifest is
`tmp/highest-weight-normalizer-source-manifest-20261107.json`.
No whole-project build, commit, staging, push, or remote publication is
asserted. Concurrent unrelated changes are preserved.

## Next compact-root assertion

The following argument specifies the next unformalized construction;
it is not part of the proved scope above. It gives a route which also
allows a center in the compact Lie algebra.

Let \(\mathfrak u\) be the original real compact Lie algebra, let
\(\mathfrak t\) be its real Cartan, and let \(B\) be the negative
definite invariant form obtained by restricting the ambient Killing
form through the actual injective differential. Let \(\alpha\ne0\)
be a compact adjoint root and choose \(E\ne0\) in its ordinary root
space. Conjugation is taken relative to \(\mathfrak u\).

First establish that \(\alpha\) is purely imaginary on
\(\mathfrak t\), using skew-adjointness for \(B\), as in the
existing compact imaginary-root normalization proof. Then
\(\overline E\) has weight \(-\alpha\) and
\(H_1=[E,\overline E]\) belongs to the zero root space
\(\mathfrak t_{\mathbb C}\). It is a purely imaginary Cartan
vector. The following values of the complex bilinear extension
\(B_{\mathbb C}\) are real and satisfy
\[
B_{\mathbb C}(E,\overline E)<0,
\qquad
B_{\mathbb C}(H_1,H_1)
=\alpha(H_1)B_{\mathbb C}(E,\overline E).
\]
The root is nonzero, so invariance also excludes \(H_1=0\).
Negativity of \(B\) on real vectors therefore makes the left side
strictly positive. Thus \(\alpha(H_1)\) is negative real. Put
\[
c=-\operatorname{Re}\alpha(H_1)/2>0,\qquad
E_0=E/\sqrt c,\qquad F_0=-\overline E/\sqrt c,
\qquad H_\alpha=-H_1/c.
\]
These vectors satisfy the normalized rank-one brackets. The vector
\(Y=E_0-F_0\) is real compact. The existing cubic adjoint rotation
argument should give, for every \(X\in\mathfrak t_{\mathbb C}\),
\[
\exp\bigl((\pi/2)\operatorname{ad}Y\bigr)X
=X-\alpha(X)H_\alpha.
\]
Realize this rotation in the original compact group by its original
exponential. On the tested imaginary coroots, \(\alpha(X)\) is real,
so this gives exactly the reflection formula used by the new theorem.

For an element \(H_0\) positive on the chosen roots in real
evaluation, take
\(q(X)=\operatorname{Re}B_{\mathbb C}(H_0,X)\). Invariance gives
\[
q(H_\alpha)
=\operatorname{Re}\alpha(H_0)\,B_{\mathbb C}(E_0,F_0)>0.
\]
Thus the same normalized triples supply the common positive functional
required in the finite-orbit theorem, without an intrinsic Killing-form
hypothesis on \(\mathfrak u\). Preservation of the original ambient
fundamental Cartan and tested imaginary coroot set must then be proved
for these original compact rotations.

Concurrent sources inspected during this review provide useful original
maps for the later application. `OriginalSplitLinearRootData.lean`
contains `exists_original_splitLinear_root_data`, constructing the
original normalized roots, coroot cocharacters, integrated rank-one
maps, and compact rotations from the original split algebraic torus.
`CoveringLieEquivalence.lean` contains
`exists_real_complex_lieEquiv_of_localDiffeomorph`, retaining the actual
real differential and its actual complexification. These declarations
should be inspected and used when their precise hypotheses hold, rather
than reconstructing their maps. They do not supply the missing
root-system classification or the compact-root reflection assertion.
