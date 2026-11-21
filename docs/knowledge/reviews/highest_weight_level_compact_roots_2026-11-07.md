# Review: ordinary compact roots and actual highest-weight subtraction

The complete highest-weight level characterization remains staged. The
original theorem and written proof are unchanged, as checked against the
saved original body. Seven principal assertions in three new modules
discharge the ordinary-root, opposite-root, and actual lowering assertions
described below.

## Mathematical scope and fidelity

`CompactCartanRootSpaces.lean` restricts the ambient Cartan's semisimple
adjoint action to the actual range of an injective complex Lie map. The
result is transferred to its domain by that same map. Consequently the
existing generalized adjoint root spaces of a nilpotent subalgebra
mapping into the Cartan equal their ordinary weight spaces. The real
corollary uses the actual complexification of the original injective
map and the original inverse-image Cartan. No compact intrinsic Killing
hypothesis is imposed.

`CartanRootNegation.lean` proves opposite-root symmetry from a
nondegenerate invariant bilinear form and ordinary root spaces. For
the actual compact algebra this form is constructed, rather than
assumed: pull back the ambient real Killing form through the original
injective map into the Cartan-involution fixed algebra. It is negative
definite, hence nondegenerate. In a real basis its determinant remains
nonzero after complexification. The resulting form is the pullback of
the ambient complex Killing form and is invariant. Thus opposite-root
symmetry applies to the same actual inverse-image Cartan, including
when the compact algebra has a center.

`CompactRootHighestWeight.lean` applies to the actual complexified
differential of the original smooth irreducible representation of a
connected group. The original semisimple fixed-Cartan hypotheses and
a Cartan element regular for real root evaluation imply a usual
highest vector and ordinary-weight subtraction by genuine positive
roots. The positive roots in the conclusion are precisely the
complex-linear functionals having nonzero original adjoint root space
and strictly positive real evaluation. The negative algebra is spanned
by their negatives by the proved opposite-root symmetry. Both
triangular sums, ordinary negative spanning, actual differentiated
irreducibility, and the usual highest-vector conditions are proved
within the application. Subtraction is not part of the definition of
highest weight, and the positive-root family is not enlarged to all
positive linear functionals.

The map identifying the represented real Lie algebra with the ambient
fixed algebra is a parameter of the application. In the full covering
theorem it must be the original projection differential, transported to
the original identity-component constituent. The original maximal torus
and chosen positive system must still be identified, with a compatible
regular element. The compact Weyl action and chamber assertion, original
root-system recognition, and componentwise reductive reduction remain.

## Verification

Each of the three new sources passed its own fresh isolated source
check. The completed local diagnostics are retained in
`tmp/highest-weight-compact-root-lsp-final-20261107.json`: versions
5, 6, and 4 respectively have no errors or warnings and no remaining
processing. All source lines have at most 100 characters, and the
sources contain no proof placeholders or new axioms.

The report `tmp/highest-weight-compact-root-axioms-20261107.log` checks
all seven new principal declarations and thirteen earlier declarations.
All twenty use only `propext`, `Classical.choice`, and `Quot.sound`.

The knowledge check reports zero errors and 28 warnings. The
reverse-reference check reports 1762 aligned declarations, 76
Markdown-only entries, 14 Lean-only declarations, and zero
cross-mismatches. The Lean-only warnings concern the separate
linear-pseudospherical, algebraic-root-endpoint, geometric-Borel, and
torus-cocharacter work; none concerns the three admitted nodes.

The fresh preview is `tmp/highest-weight-compact-root-preview-20261107`.
The ordinary-root, opposite-root, actual highest-weight, and full staged
theorem pages contain respectively 39, 38, 25, and 316 mathematical
expressions, with zero rendering errors or reported issues. The three
new pages were inspected visually, including the real-complex Cartan
corollary, the constructed invariant form, root negation, and the
genuine positive-root subtraction statement. No page contains an
unresolved node reference. The report is
`tmp/highest-weight-compact-root-render-20261107.json`.

All previously recorded Lean sources and objects in the preceding
irreducibility manifest retain their hashes, except the umbrella
source's authorized import additions. The final source and object
manifest is `tmp/highest-weight-compact-root-source-manifest-20261107.json`.
No whole-project build, commit, staging, push, or remote publication is
asserted. Concurrent unrelated changes are preserved.
