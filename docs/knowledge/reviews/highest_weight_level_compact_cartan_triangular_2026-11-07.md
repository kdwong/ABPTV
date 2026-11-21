# Review: the compact Cartan and constructed triangular root sums

The original highest-weight characterization remains staged. Its statement
and mathematical proof are unchanged. The assertions below retain their
own hypotheses and do not establish the complete reductive theorem.

## Mathematical scope

`CompactFixedCartan.lean` proves that the inverse image of the original
ambient Cartan under the compact-subgroup differential is a Cartan, over
the real numbers and after complexification. The ambient algebra is
semisimple and has the original Cartan involution. Its fixed Cartan part
is assumed self-centralizing. Normalization implies centralization by
invariance and negative definiteness of the Killing form. Differential
injectivity and its fixed range are derived for the original covering
preimage. Identification with the prescribed maximal torus remains a
separate application.

`RootTriangularDecomposition.lean` constructs the positive and
nonnegative root subalgebras from the existing generalized adjoint root
spaces, indexed by complex-linear functionals. The negative-plus-
nonnegative sum is the full algebra. For a Cartan and real evaluation
regular on its nonzero roots, the nonnegative sum is Cartan plus positive.
Neither the original positive system nor its compatible element is
assumed to have been identified by this construction.

`PositiveRootHighestWeight.lean` proves existence of an ordinary highest
vector for the constructed positive generalized-root algebra. The
definition remains a nonzero ordinary Cartan-weight vector annihilated by
the positive algebra. Maximality of the real evaluation of a generalized
weight and the generalized root-space product establish annihilation.
No ordinary adjoint spanning assertion is assumed.

## Verification

All three sources passed isolated source checks. The report
`tmp/highest-weight-compact-triangular-axioms-final-20261107.log` checks
the seven new declarations and six earlier assertions; all thirteen
depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The final knowledge check reports zero errors and 28 warnings. The final
reverse-reference check reports 1755 aligned declarations, 76 Markdown-only
entries, 13 Lean-only declarations, and zero cross-mismatches. Existing
unrelated warnings are retained.

The fresh preview is
`tmp/highest-weight-compact-triangular-preview-20261107`. Its compact
Cartan, positive-root definitions, triangular sums, positive-root highest
vector, and full staged theorem contain respectively 42, 11, 23, 26,
and 316 rendered mathematical expressions. The rendering report records
zero errors and no unresolved references. The four new pages were
inspected visually, including the defining generalized-root formula,
strict positivity condition, both triangular sums, and ordinary-vector
conclusion.

The chosen positive-root identification, actual lowering application,
compact Weyl action and chamber assertion, original root-system
identifications, and componentwise reductive reduction remain necessary.
No whole-project build, commit, staging, push, or remote publication is
asserted.
