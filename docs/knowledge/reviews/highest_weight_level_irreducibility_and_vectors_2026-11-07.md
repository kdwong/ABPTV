# Actual differentiated irreducibility and highest-weight vectors

## Mathematical scope and alignment

The original full ABPTV Lemma 4.18 remains staged. Its mathematical
statement and written proof are unchanged against the saved 2026-11-06
source. Four prerequisites are admitted in this assertion group.

`FiniteRepresentationLieDifferential.lean` now exposes a theorem
combining its existing smooth unit-group realization with its actual
orbit-differential comparison. The underlying representation and
differential are unchanged. The earlier two bracket assertions retain
their statements and proofs.

`FiniteRepresentationIrreducibility.lean` proves that a complex subspace
preserved by the original orbit differential is preserved by the
original connected group. It carries the original subspace by the
finite-basis equivalence only to use the convergent endomorphism
exponential series. Naturality of the actual differential and Lie
exponential gives invariance under exponentials. The proof uses the
existing submodule stabilizer and connected generation. Consequently,
the actual complexified differentiated action of an irreducible group
representation is irreducible on its original vector space. Neither
compactness nor a separately supplied infinitesimal action is assumed.

`HighestWeightVector.lean` transcribes the usual definition: a highest
vector is nonzero, belongs to the ordinary Cartan-weight space, and is
annihilated by the positive subalgebra. The definition contains neither
generation nor the desired weight subtraction conclusion. The
existence theorem chooses a generalized weight maximizing its real
evaluation at an element positive on the prescribed positive ordinary
weight spaces. Engel's theorem supplies an ordinary vector of that
weight. A positive operator carrying it to a nonzero vector would give
a strictly larger generalized weight, so every positive operator kills
it. The final theorem applies the preceding lowering result to these
usual vector conditions and the stated triangular sums.

`FiniteRepresentationHighestWeight.lean` combines these results for the
actual original smooth connected-group representation. Given the
prescribed nilpotent Cartan, positive and negative ordinary weight
spaces, a positive Cartan element, and the two triangular sums, it
constructs a usual highest-weight vector and proves the subtraction
property for every actual ordinary weight. Differentiated
irreducibility and the subtraction property are derived, not supplied
as additional hypotheses.

All seven new public declarations have individual Blueprint references.
The definition entry is formalized with accepted definition verification;
the other three entries are proved with accepted statement and proof
verification. All four entries are aligned with their actual assertions.
The design ledger records the ordinary highest-vector definition and
the unchanged actual representation and differential.

## Verification

The three changed or new source modules and the additional actual
highest-weight application passed Lean diagnostics without errors or
warnings and were compiled afresh into the isolated library. The
affected differentiated representation and both weight dependents were
also recompiled. Reports under `tmp/` are:

- `highest-weight-irreducibility-prerequisites-source-20261107.log`;
- `highest-weight-irreducibility-source-20261107.log`;
- `highest-weight-irreducibility-weight-dependents-source-20261107.log`;
- `highest-weight-vector-source-20261107.log`;
- `highest-weight-actual-highest-weight-source-20261107.log`.

The axiom report `highest-weight-irreducibility-axioms-20261107.log`
covers all seven new declarations and six earlier assertions: both
actual differential bracket identities, the original-cover ordinary
weight criterion, the actual fixed-Cartan isomorphism, highest-weight
subtraction from positive annihilation, and the signed highest-weight
spectral criterion. All thirteen depend only on `propext`,
`Classical.choice`, and `Quot.sound`. Objects were written to separate
files before replacement, preserving existing hardlinked objects.

The final knowledge check reports zero errors and 28 existing warnings.
No warning concerns the four new entries. The reverse-reference check
reports 1748 matching references, 76 Markdown-only references, nine
Lean-only references from other work, and zero cross-mismatch. Reports
are `highest-weight-irreducibility-knowledge-final-20261107.log` and
`highest-weight-irreducibility-reverse-20261107.log`.

The final separate preview is
`tmp/highest-weight-irreducibility-preview-r2-20261107`. The actual
irreducibility, highest-vector definition, vector existence, actual
highest-weight application, and full staged theorem render respectively
39, 12, 35, 22, and 316 mathematical expressions with zero mathematical
rendering errors or reported issues. The four new pages were inspected
visually, including the irreducibility corollary and the strict inequality
in the maximal-weight proof. No rendered page contains an unresolved
node reference. The report is
`highest-weight-irreducibility-render-20261107.json`.

The source and object manifest is
`tmp/highest-weight-irreducibility-source-manifest-20261107.json`.
The progress history and offline progress page record the exact admitted
scope and retain the staged status of the original theorem. No
whole-project build, commit, staging, push, or remote publication is
asserted. Other tasks' source changes and processes are preserved.

## Next original compact-Cartan assertions

The original compact Cartan's fixed part must be identified as a Cartan
of the represented compact Lie algebra, using its actual differential
and the original fundamental-Cartan maximality. Under the semisimple
ambient hypotheses, a vector normalizing the fixed Cartan centralizes
it: for its bracket with a Cartan vector, invariance of the Killing
form and commutativity of the ambient Cartan give zero squared Killing
norm; negative definiteness on the fixed algebra makes the bracket
zero. The original centralizer assertion then places the normalizing
vector in the fixed Cartan.

Construct its positive and negative root Lie subalgebras and prove the
triangular sums. Do not assume that ordinary adjoint weight spaces
span without justification. Mathlib's `LieAlgebra.rootSpace` is the
generalized weight space, and the following existing assertions give
a route using those original Cartan root spaces:

- `LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace`;
- `LieAlgebra.rootSpaceWeightSpaceProduct`;
- `LieAlgebra.rootSpace_zero_eq`;
- `LieAlgebra.cartan_sup_iSup_rootSpace_eq_top`.

The two highest-vector arguments can also be extended to these
generalized root spaces using the existing product assertion and the
same generalized-weight independence. The definition of highest vector
remains the ordinary Cartan-weight and positive-annihilation definition.

The compact Weyl action and dominant-chamber assertion, original
root-system coordinate identifications, and componentwise reductive
reduction remain necessary for the full original theorem.
