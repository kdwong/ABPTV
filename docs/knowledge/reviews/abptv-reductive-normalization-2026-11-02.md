# Reductive normalization without a complementary-ideal hypothesis

The characteristic-zero reductive decomposition is now checked on the
original Lie-algebra carriers. If the solvable radical of a finite-dimensional
Lie algebra is central, its center and its actual derived ideal are
complementary, and the intrinsic Killing form of the derived ideal is
nondegenerate. The main declarations are `isCompl_center_derivedSeries`
and `isKilling_derivedSeries` in `ReductiveRootNormalization.lean`.

The central-ideal complement has a direct Casimir proof. For a central
ideal I with Killing quotient Q, the action of Q on the original algebra
L gives a Casimir operator C. The checked Killing-dual trace calculation
shows that the Casimir acts as the identity on the adjoint module of Q.
Naturality gives qC=q, and centrality gives C(I)=0. Thus C is an
equivariant projection with image an ideal complementary to I. The
original quotient, adjoint action, Casimir, and Killing-dual basis are
retained throughout.

The pinned TauCeti reductive theorem now uses this checked central
complement. Its full mathematical statement is unchanged. The required
source has 13 modules, two already present in the package; the eleven
additions give 231 recorded source modules in total. The proof substitution
and every source adaptation are explicit in the reductive compatibility
patch. This addition does not include the highest-weight classification.

The derived-Cartan normalization, sign, universal integration, linear
integration, and original covered-fixed-subgroup rotation theorems have
been checked again with their complementary-ideal assumption removed.
Their central-radical and supplied derived-Cartan hypotheses remain
explicit. The complete types were inspected and contain no
ComplementedLattice hypothesis.

The new declaration
`exists_derived_cartan_root_rankOneHom_of_algebraicGroup` constructs both
the normalized nonzero Lie homomorphism and its unique smooth integration
on Ma's original real SL2 into the original algebraic real-point group.
It assumes neither homomorphism, a faithful representation, an ideal
complement, nor a period. It retains central radical and the actual
derived-Cartan and Cartan-differential hypotheses. Its home is the proved
original algebraic-group integration node.

The five principal external assertions and all eight checked strengthened
main declarations have only propext, Classical.choice and Quot.sound.
Focused checks of all changed principal modules succeeded. The knowledge
check has zero errors and 21 inherited warnings; the reverse check has
653 linked declarations, 69 mathematical-only entries and zero mismatches.
The design linter retains 15 earlier findings, with none in the changed
normalization and integration modules.
The updated topic umbrella also passed its focused Lean check. All ten
original dependency entries and actual revisions are preserved, and all
231 recorded external source hashes agree. The fresh blueprint preview
has 339 nodes, 704 HTML pages, 722 Lean links and 136 module links, with
zero static issues or broken links. All 40 checked dependency paths pass
through the full staged root theorem to the two main targets.

The full ABPTV root-rotation theorem remains staged without a Lean
witness. Deducing central radical for the original algebraic group's
actual tangent algebra, constructing and identifying the relevant Cartan
and roots, comparing the diagonal with the original algebraic coroot for
all nonzero real parameters, and proving endpoint membership in the
original M remain. These obligations are not replaced by assumptions
hidden in the newly constructed maps.

No commit, push, or full Langlands build is claimed.
