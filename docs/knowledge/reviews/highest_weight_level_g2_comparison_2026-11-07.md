# Highest-weight level: both comparisons in type G2

The full highest-weight characterization remains staged and incomplete. Both type-G2 generator–coroot comparisons are now proved under the stated semisimple smooth central-double-cover hypotheses. In particular, the forward comparison constructs its root family; the converse no longer has a maximal-root-length hypothesis.

## Exact statements and proof

`G2NoncompactCoroot.lean` proves `Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_g2_noncompact_coroot`. For a real subalgebra whose complexification is a Cartan of type G2, every root space negated by the complexified Cartan involution has a coroot compact-identity-component conjugate, up to sign, to an original normalized split generator. The result applies to either root length. Its key point is that no nonparallel G2 root has integral Cartan pairing two. The adjoint eigenvalue-two space of every coroot is therefore exactly its one-dimensional root space. The existing normalized conjugate-root and Cayley arguments give a real triple with the same one-dimensional upper eigenspace. Compact conjugacy into the original split Cartan and sign uniqueness identify the resulting generator.

`G2SplitGenerator.lean` proves `Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_g2_split_generator`. The original split root system has type G2. At every prescribed stable real Cartan with self-centralizing fixed part, every original split generator is compact-identity-component conjugate, up to sign, to a noncompact imaginary coroot. The proof constructs the orthogonal basis consisting of the distinguished short root and the root three times that short root plus twice the distinguished long root. Mathlib's exhaustive twelve-root theorem proves that these two roots span and represent both squared root lengths. Their strong orthogonality and the zero common root kernel are proved. Simultaneous Cayley conjugation gives a compact Cartan; equal-length Weyl transport and covered fundamental-Cartan conjugacy yield the assertion for every prescribed split root.

Both results concern the original double cover and its original inverse-image compact subgroup. Only the base group needs a faithful smooth real matrix representation. The base fixed subgroup is compact. The original covering differential relates the prescribed Cartan involutions; no faithful representation or group involution is imposed on the total cover. The normalized split root homomorphisms retain their original negative-transpose compatibility.

## Verification and admission

Both complete source files passed Lean checks and were compiled afresh into the isolated library. The reports are `tmp/highest-weight-g2-noncompact-converse-source-20261107.log` and `tmp/highest-weight-g2-forward-source-20261107.log`. The forward file retains two private-proof suggestions to replace simpa with simp. The files have 300 and 385 lines, respectively; every line is within 100 columns, and neither file has a proof placeholder.

`tmp/highest-weight-g2-comparison-final-axioms-20261107.log` reports only propext, Classical.choice, and Quot.sound for both declarations. Neither proof depends on sorryAx or an additional custom axiom. The isolated objects were written as new files before replacement, preserving shared hardlinked objects.

The admitted entry is `unitary_shimura.g2_noncompact_coroot_conjugacy`, with accepted statements and proofs and aligned declaration references. The umbrella imports and compact-type catalogue were updated. The original full theorem statement and written proof remain unchanged verbatim, independently compared against the preserved cover-progress checkpoint; only its prerequisite list and formal-status discussion changed. The dated progress and offline progress page were regenerated.

The knowledge check reports zero errors and 28 warnings. The reverse-reference check reports 1658 matching references, 76 Markdown-only references, 12 Lean-only references, and zero cross-mismatch. None of the unmatched Lean declarations belongs to these two files; concurrent work accounts for the extra outstanding references. The reports are `tmp/highest-weight-g2-comparison-knowledge-20261107.log` and `tmp/highest-weight-g2-comparison-reverse-20261107.log`.

The separate local preview is `tmp/highest-weight-g2-comparison-preview-20261107`. The G2 entry and full staged theorem have 94 and 316 mathematical expressions, respectively, with zero mathematical rendering errors or reported issues. The G2 statements and both proofs were inspected visually. The report is `tmp/highest-weight-g2-comparison-render-20261107.json`.

No full project build, commit, push, or remote publication is asserted. The goal remains active. All temporary paths are relative to `C:/Users/kayue/Desktop/ABPTV`.

## Remaining original obligations

The required long-root families in types B of even rank, C, and F4, and the noncompact short-coroot comparison in odd-rank type B, remain. The componentwise reductive reduction, including the root-system identifications for the original groups, and the application to the actual highest-weight constituent remain. The general theorem is not proved by these two declarations alone.

For the odd-rank type-B converse, the proposed direct argument takes a selected noncompact short root v. For any other noncompact short root beta not equal to either sign of v, beta minus v is a compact long root; its compact Weyl reflection sends v to beta. A uniform realization of compact imaginary root reflections in the original covering compact identity component is therefore a useful next assertion. It also supplies part of the actual compact Weyl argument required by the highest-weight application. This proposed assertion is not recorded as proved here.

Incremental Lean diagnostics are now available through the temporary client `tmp/highest_weight_lean_lsp.py`, with raw messages in `tmp/highest-weight-lean-lsp-messages.jsonl`. This avoids reloading the imports after each proof edit. Source acceptance and axiom checks still use the focused isolated-object procedure. The separate scratch deduction `tmp/HighestWeightSpanningLongRootFamilies.lean` has accepted incremental diagnostics but has not been admitted or given an axiom report.
