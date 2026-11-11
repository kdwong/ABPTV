# Differential determination of actual algebraic cocharacters

The node `tori.cocharacter_differential` and module
`LanglandsLean.AlgebraicGroups.Tori.CocharacterDifferential` prove that
two actual algebraic cocharacters with smooth real-point maps and the
same actual differential at one are equal as group-scheme morphisms.
Equality on the tangent vector one suffices. Equality of their values
at minus one follows.

The multiplicative group scheme, its represented Hopf group law, the
cocharacter type, and the target real-point carrier are all the existing
project objects. Multiplicativity of the evaluation point is proved
through the existing Yoneda representation and Laurent comultiplication.
The real-point homomorphism is the actual Yoneda map of the given
cocharacter, composed with the proved real-unit homomorphism.

Mathlib's existing manifold on the real units is retained. The target
point group carries a supplied Hausdorff boundaryless real Lie topology
and atlas. Smoothness of each actual cocharacter map is an explicit
hypothesis. No canonical algebraic-to-smooth comparison is asserted.

The proof first establishes, for arbitrary smooth homomorphisms from
the real units to a Hausdorff boundaryless real Lie group, that equal
differentials imply equality on positive real units. Compose with the
ordinary real exponential, derive the subgroup laws from the actual
homomorphism laws, and apply the existing uniqueness theorem for
smooth one-parameter subgroups. The algebraic separation theorem then
extends equality to the entire multiplicative group scheme. This order
also makes the generic Lie-group argument independent of the categorical
presentation of the target point group.

The parent agent independently reviewed the full mathematical argument
and accepted its alignment, including the explicit supplied-atlas
qualification. The original group laws and brackets are unchanged.

The eight principal declarations are:

- `Langlands.Tori.gmRealPoint_mul`;
- `Langlands.Tori.gmRealPoint_one`;
- `Langlands.Tori.gmRealPointHom`;
- `Langlands.Tori.cocharacterRealMap`;
- `Langlands.Tori.cocharacterRealMap_apply`;
- `Langlands.Tori.cocharacter_ext_of_mfderiv_eq`;
- `Langlands.Tori.cocharacter_neg_one_eq_of_mfderiv_eq`;
- `Langlands.Tori.cocharacter_ext_of_mfderiv_apply_eq`.

The exact final production module compiled with exit code zero and no
diagnostics, producing its compiled module in the existing build
directory. The log is
`C:/Users/kayue/Desktop/ABPTV/tmp/cocharacter-differential-production-final.log`.
The earlier scratch and production attempts are not the final check.
All eight principal declarations were inspected for axioms and use only
`propext`, `Classical.choice`, and `Quot.sound`. The closed types of the
main differential theorem, the tangent-vector version, the real-point
homomorphism, and multiplicativity were also inspected. The log is
`C:/Users/kayue/Desktop/ABPTV/tmp/cocharacter-differential-axioms.log`.

The exact paper connection is ABPTV, Section 4, printed p. 711, the
diagonal cocharacter identity preceding equation (4.7). This theorem is
auxiliary background for identifying two genuine algebraic cocharacters
from their actual differential. It does not construct the algebraic
rank-one homomorphism or the coroot cocharacter, and it does not deduce
algebraicity from smoothness. Those existence and comparison assertions
remain separate obligations of the full root-rotation theorem.

All changes are local; no commit or push was performed.
