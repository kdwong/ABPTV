# Derived Lie algebra reduction and root normalization

Date: 2026-11-01.

The checked module is `LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization` (393 lines, 17 principal declarations). Its home node remains `unitary_shimura.semisimple_root_normalization`. The corresponding statements, proofs, and exact distinction from the full ABPTV theorem are recorded in that node. The new assertions are auxiliary background for the normalization following ABPTV (4.3), printed p. 710, rather than separately numbered paper statements.

## Mathematical scope

Over an arbitrary field, nonzero simultaneous and generalized root spaces lie in the actual derived ideal. Generalized root spaces require the stated nilpotence of the acting subalgebra; no diagonalizability or ambient Killing nondegeneracy is assumed. The existing real matrix sl2 equals its derived ideal, so each of its Lie homomorphisms factors uniquely through the actual derived ideal of its codomain. Nonvanishing and Cartan intertwining are preserved. Actual Lie automorphisms restrict to that same ideal.

For a finite-dimensional characteristic-zero Lie algebra with central solvable radical, an ideal disjoint from the center has nondegenerate intrinsic Killing form. The proof uses Cartan's criterion on the actual ideal intersected with its Killing orthogonal and the existing equality of intrinsic and restricted Killing forms.

Under the additional hypothesis that every Lie ideal has a Lie-ideal complement, the derived ideal is disjoint from the center and consequently has nondegenerate Killing form. The complement condition is Mathlib's existing `ComplementedLattice (LieIdeal K L)`, not a new definition of reductivity. No claim is made that it has already been deduced from the supplied algebraic-group hypotheses.

For a splitting Cartan of this derived ideal, the existing semisimple root-normalization theorem now constructs root homomorphisms into the original ambient algebra, allowing nonzero ambient center. The Cartan positivity hypothesis is imposed only on the restriction to the derived ideal. The coroot value, eigenvector equations, and ambient Cartan intertwining follow through the actual ideal inclusion. The sign-uniqueness theorem first restricts arbitrary ambient homomorphisms to the derived ideal using the proved factorization.

The root index is the actual root of the supplied derived Cartan. Identification with the algebraic split torus, complete reducibility from the algebraic reductivity hypothesis, real-point/tangent comparisons, and compact differential-range comparisons remain separate assertions. This module is not a Lean witness for the full root-rotation theorem.

## Verification

- Exact final production compilation completed with exit code 0 and no diagnostics: `C:/Users/kayue/Desktop/ABPTV/tmp/reductive-root-final-production.log`.
- All 17 principal declarations were checked with `#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occur: `C:/Users/kayue/Desktop/ABPTV/tmp/reductive-root-final-axioms.log`.
- The same axiom-check file inspected full types of derived nondegeneracy, ambient existence, and sign uniqueness. The intended hypotheses are explicit; there is no ambient `IsKilling` assumption or supplied normalized family.
- No `sorry`, `admit`, or axiom declaration occurs in the module.
- The principal declaration markers and node witness list correspond in both directions.
- The root agent independently reviewed the ideal criterion and the derived normalization/sign proofs and found their scopes and mathematical arguments sound.
- The new local instance has the explicit distinct name `reductiveNormalizationDerivedKilling`.
- Targeted `git diff --check` passed; the only console note concerned normal Windows line-ending normalization.

No full project build, commit, or push was performed as part of this subtask. The full theorem's staged status was not altered.
