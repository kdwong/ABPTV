# The original Cartan and the actual derived ideal

The full root-rotation theorem remains staged. This change proves the
Cartan and root restriction needed to apply normalization to the original
ambient Lie Cartan, followed by the integration into the original real
algebraic point group.

## Mathematical assertions checked

For a Cartan subalgebra a and an ideal I whose sum with the center is the
whole Lie algebra, the actual intersection a ∩ I is a Cartan subalgebra
of I. The center lies in a, and the original Cartan is the sum of the
center and that intersection. In finite dimensions, triangularizability
of the original adjoint action is preserved on I. Restriction preserves
generalized root vectors and gives exactly the original ordinary
eigenspace equations for linear forms vanishing on the center.

For a finite-dimensional characteristic-zero Lie algebra with central
radical, apply this to its actual derived ideal. Every original nonzero
root restricts to a nonzero root there. Normalization constructs the Lie
homomorphism and its sign-uniqueness conclusion for the original root.
No derived Cartan, restricted root, or normalized homomorphism is an input.

The new corollary in `AffineRootIntegration.lean` applies this construction
to the actual tangent Lie algebra of the original algebraic real points
and constructs the unique smooth map on Ma's original real SL2, with its
full differential. Neither a faithful representation nor an integrating
map is supplied.

## Verification

The focused checks succeeded for:

- `AlgebraicGroups/RootData/DerivedCartan.lean`;
- `RepresentationTheory/RealCoveringGroups/AmbientRootNormalization.lean`;
- the extended `RepresentationTheory/RealCoveringGroups/AffineRootIntegration.lean`;
- the RootData and RealCoveringGroups umbrella modules.

All twelve principal theorem declarations have only `propext`,
`Classical.choice`, and `Quot.sound` among their axioms. The complete
signatures of the normalization, sign, and original-group integration
theorems were inspected. There is no supplied derived Cartan or restricted
root hidden among their arguments. No `sorry`, `admit`, or axiom declaration
was introduced. The design linter retains fifteen findings, all in
unchanged inherited files. One local-instance style warning in the generic
root restriction proof is recorded; it does not affect the checked proof.

The final knowledge check reports zero errors and twenty-two warnings:
the expected dirty-checkout warning and twenty-one inherited proof-placeholder
references. The reverse check reports 665 matched declarations, 69 inherited
MD-only references, and zero Lean-only or cross-mismatched declarations.

The republished full statement graph has 341 nodes and 926 edges; the
ABPTV view has 94 individual statements and 264 edges. Both are acyclic.
Both new nodes have dependency paths to the full root-rotation theorem
and to the two principal ABPTV theorem goals. The full root-rotation node
retains status `staged` and has no Lean witness.

One missing compiled dependency, `VariationalLevelZeroWitness`, was restored
from its unchanged pinned source after the earlier full build was stopped.
No external source, package revision, original point carrier, group law,
topology, Lie bracket, or root definition changed. No full project build,
commit, or push was performed for this change.

## Remaining scope

Central radical and the splitting ambient Cartan still have to be deduced
and identified from the original algebraic group and Borel--Cartan setup.
The comparison with algebraic torus characters and the algebraic coroot
at every nonzero real parameter, including -1, remains unproved. Membership
of the prescribed endpoint in the original M remains unproved. None of
these assertions follows merely from the Cartan-intersection theorem.

The two new proved nodes are explicitly linked into the full theorem's
prerequisites, with their relation to ABPTV (4.3), p. 710 stated separately
from the paper's numbered results.
