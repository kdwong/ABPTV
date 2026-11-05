# Derived Cartan positivity and central radical

Date: 2026-11-02.

The full root-rotation theorem remains staged. This review records a
proved implication used in its normalization step and its application to
the original algebraic real-point group and covering subgroup.

## Mathematical statements

Let \(L\) be a finite-dimensional Lie algebra over a field \(k\), and
put \(D=[L,L]\). If the solvable radical of \(D\) is zero, then the
solvable radical of \(L\) equals its center.

Indeed, \(\operatorname{rad}(L)\cap D\) is a solvable ideal of \(D\)
and therefore vanishes. Every bracket of an element of \(L\) with an
element of \(\operatorname{rad}(L)\) belongs to this intersection.
The ambient radical is thus central. The reverse inclusion follows
because the center is an abelian ideal.

Let now \(L\) be real and let \(\vartheta\) be a Lie automorphism.
Positive definiteness of
\[
X\longmapsto-B_D(X,\vartheta|_D X)
\]
implies nondegeneracy of the intrinsic Killing form \(B_D\). Its radical
is consequently zero, and the preceding implication gives
\(\operatorname{rad}(L)=Z(L)\). Involutivity is not needed for this
implication.

The application takes the actual tangent Lie algebra of the original
real algebraic group. For an actual smooth involutive group automorphism,
the manifold chain rule proves involutivity of its actual differential.
Together with the stated positive form, this supplies the Cartan condition
on the derived ideal. The existing original ambient-Cartan theorem then
constructs the normalized Lie homomorphism, its smooth integration,
covering lift and original subgroup-valued compact curve. For a fixed
complex representation space, the integral or half-integral spectral
conclusions follow as before.

## Scope and provenance

The algebraic group, real-point topology, tangent Lie algebra, derived
ideal, radical, Cartan form, positive quadratic form, original covering
preimage and subgroup atlas are retained. No definition is changed and no
new reductivity or Cartan predicate is introduced.

The positive form, original ambient splitting Lie Cartan, its negation
by the Cartan differential, and the compatible original subgroup Lie
structure and smooth projection remain explicit hypotheses. Identifying
these with the original algebraic Cartan and group-level Cartan choices,
and proving the algebraic coroot differential identity, remain separate
obligations of the full theorem.

These are structural justifications for the normalization following
ABPTV (4.3), p. 710, and for the rotation and spectrum discussion following
(4.6)--(4.7), pp. 711--712. They have no separate ABPTV theorem numbers.

## Lean evidence

The following modules were checked from their actual sources:

- `DerivedCartanRadical.lean`;
- `PositiveCartanRootRotations.lean`;
- the affected `RepresentationTheory.RealCoveringGroups` umbrella.

The three radical and positive-form lemmas and the original-subgroup
construction depend only on `propext`, `Classical.choice` and `Quot.sound`.
The statement of the latter has no independent central-radical or derived
semisimplicity premise. The representation space is fixed before its
existentially quantified maps and curve; this quantifier order is retained
in the additional blueprint corollary.

Records under `ABPTV/tmp/`:

- `derived-cartan-radical-production.log`;
- `derived-cartan-radical-verification.log`;
- `positive-cartan-root-rotations-production.log`;
- `positive-cartan-root-rotations-verification.log`;
- `coroot-positive-cartan-real-covering-umbrella.log`;
- `coroot-positive-cartan-knowledge-check.log`;
- `coroot-positive-cartan-reverse-check.log`.

The knowledge check reports zero errors and the inherited 22 warnings.
The reverse witness check reports 694 matched links, 69 inherited
Markdown-only links, zero Lean-only links and zero cross-mismatches.
The full theorem retains its original staged status and has no Lean
witness. No commit or push was made.

The final local graph has 345 statements and 961 dependency edges; its
ABPTV topic graph has 98 statements and 299 edges. Both are acyclic, and
the new comparison has paths to the full root-rotation goal and both
principal ABPTV goals. The comparison page is served with status proved,
and the full theorem page with status staged; both return HTTP 200.
The final design lint has the same 15 inherited findings in untouched
files and none in the new modules. All nine new source modules have no
proof placeholders or axiom declarations and satisfy the file-size and
100-character line-width rules.
