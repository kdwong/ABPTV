# Highest-weight level: compact short coroots at a prescribed fundamental Cartan

The original characterization remains staged. The compact short-coroot converse has now been proved at every prescribed fundamental Cartan under the explicit root-family hypothesis below.

## Exact statement

The groups are the original smooth central double cover and its base, with semisimple real Lie algebras. The base has a faithful smooth real matrix representation and a smooth automorphism whose differential is a Cartan involution and whose fixed subgroup is compact. The total Lie algebra involution is intertwined by the actual covering differential. No group involution or faithful matrix representation is imposed on the total cover.

The original split root system is irreducible and not of type G2. The supplied family consists of strongly orthogonal roots of maximal canonical squared length, and its normalized compact generators have self-centralizing span in the fixed Lie algebra. For any prescribed stable real Cartan with self-centralizing fixed part, every compact imaginary strictly short coroot is conjugate, up to sign, to an original normalized split generator of the same length under the original inverse-image compact identity component.

The proof constructs the actual Cayley Cartan from the supplied family. It then uses the accepted covering-group Cartan conjugacy and the root correspondence preserving coroots, compactness, and canonical squared lengths. The final conjugating element is the product of two elements of the original compact identity component.

The root family is still supplied: this theorem does not prove its existence in every required component.

## Declarations and verification

The declaration is `Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_compact_short_coroot_at_fundamentalCartan` in `CoveredShortCorootAtFundamentalCartan.lean`. Its statement is unchanged from the first complete draft. It is registered at the admitted node `unitary_shimura.compact_short_coroot_at_fundamental_cartan`.

The isolated source check succeeded. The report is `tmp/highest-weight-covered-prescribed-short-revised-source-20261106.log`. The only source warning records that the stability hypothesis named `hbStable` is not explicitly used; that original hypothesis was retained. The proof uses compactness of the prescribed root space to establish the needed imaginary-root property after transport.

The axiom report `tmp/HighestWeightPrescribedCompactShortAxioms.lean` succeeded and lists only `propext`, `Classical.choice`, and `Quot.sound`. Its output is `tmp/highest-weight-prescribed-compact-short-final-axioms-20261106.log`. There is no `sorryAx` or additional custom axiom.

The knowledge check reports zero errors and 28 warnings. The reverse-reference check reports 1640 matching references, 76 Markdown-only references, seven Lean-only references, and zero cross-mismatch. Their reports are `tmp/highest-weight-prescribed-short-knowledge-20261106.log` and `tmp/highest-weight-prescribed-short-reverse-20261106.log`. The original theorem statement and written proof remain unchanged verbatim; its metadata now names the new direct prerequisite and its formal-status discussion records the proved converse.

The new result page and the full staged theorem render in `tmp/highest-weight-prescribed-short-preview-20261106`, with 51 and 313 mathematical expressions. Both have zero mathematical rendering errors and no reported rendering issues. Their mathematical content was inspected visually. The report is `tmp/highest-weight-prescribed-short-render-20261106.json`.

The umbrella imports, compact-types catalogue, dated progress entry, and offline progress page have been updated. No full project build, commit, or remote publication is asserted. All temporary paths are relative to `C:/Users/kayue/Desktop/ABPTV`.

## Remaining work

The appropriate families must be constructed in every required nonexceptional component. The forward comparison for arbitrary prescribed split short roots, the exceptional short-root cases in odd-rank type B and type G2, the componentwise reductive reduction, and the actual compact highest-weight application remain. The original level, root set, and all constituent choices must be retained.

The next comparison concerns Weyl transport of the original normalized split generators. The supplied-family converse is not a replacement for the full characterization.
