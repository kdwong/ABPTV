# Positive real values of algebraic cocharacters

The node `tori.cocharacter_real_points` and the module
`LanglandsLean.AlgebraicGroups.Tori.CocharacterRealPoints` retain the
existing multiplicative group scheme and the existing categorical
cocharacter group. A real unit determines an actual morphism over the
real base, induced by evaluation on the Laurent coordinate ring.

The general theorem applies to any affine target scheme. Equality at
every positive real unit implies equality of the pullbacks of every
global regular function: multiply the difference of two Laurent
polynomials by a suitable power of the variable, and apply the
finite-root theorem for ordinary polynomials. Affineness of the target
then implies equality of the scheme morphisms. The cocharacter theorem
and equality at minus one follow on the original group schemes.

The parent agent independently reviewed the statement and proof and
accepted their mathematical alignment. The Lean statement for the
general scheme theorem is slightly stronger than the real-scheme prose:
it does not require the target to carry a chosen morphism to the real
base, nor require either morphism to be over that base. The cocharacter
corollaries do retain the given real base and group laws.

The five principal declarations are:

- `Langlands.Tori.gmRealPoint`;
- `Langlands.Tori.gmRealPoint_appTop_eq_eval`;
- `Langlands.Tori.gm_hom_ext_of_pos`;
- `Langlands.Tori.cocharacter_ext_of_pos`;
- `Langlands.Tori.cocharacter_neg_one_eq_of_pos`.

The production module compiled without diagnostics using focused
`lake env lean`, with its compiled module written to the existing local
build directory. The log is
`C:/Users/kayue/Desktop/ABPTV/tmp/cocharacter-real-points-production.log`.
The axiom inspection of all five declarations reports only `propext`,
`Classical.choice`, and `Quot.sound`; the complete theorem types were
also inspected. The inspection log is
`C:/Users/kayue/Desktop/ABPTV/tmp/cocharacter-real-points-axioms.log`.
No proof placeholder or additional axiom occurs in the module.

The precise ABPTV source is Section 4, printed p. 711, the diagonal
cocharacter identity preceding equation (4.7). This is an auxiliary
separation lemma, not a separately stated theorem of ABPTV. It supplies
the extension of an established algebraic identity from positive real
units to all real units, including minus one. It does not construct the
algebraic rank-one homomorphism, prove that a smooth map is algebraic,
or identify the algebraic coroot from the differential alone.

The survey found no existing construction of algebraic root subgroups
or of the rank-one algebraic homomorphism in the current project or its
pinned Mathlib. The existing `LieRootSystem` module concerns a supplied
splitting semisimple Lie algebra and explicitly excludes comparison
with algebraic torus characters. `RealPoints` establishes the actual
regular-function topology and continuity of scheme morphisms, not a
smooth structure or algebraic-to-analytic tangent comparison. These
remain separate obligations of the full root-rotation theorem.

All changes are local. No commit or push was performed.
