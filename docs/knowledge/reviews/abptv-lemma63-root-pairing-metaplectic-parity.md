# Root-length normalization and metaplectic parity bridge

Date: 2026-11-12

`RootPairingMetaplecticParity.lean` supplies seven public theorems needed by the original Lemma 6.3 comparison.

1. The integer length for `Q.posRootForm ℤ` casts to the real canonical squared root length, directly by Mathlib's `algebraMap_rootLength`. Consequently their orders agree exactly.
2. For a maximal normalizing root, relative length one is equivalent to maximality of the compared root.
3. The existing existential type-G2 classification is transported to any maximal normalizing root: every relative length is one or one third. Maximality excludes choosing a short root as the normalizing root.
4. The reciprocal integer of a relative length is odd exactly when the root system has type G2 or the compared root is maximal. Outside G2 the reciprocal is one or two; in G2 it is one or three.
5. `exists_integral_relativeRootLength_reciprocal` constructs an integer-valued reciprocal function from that classification. Reciprocal existence is not left as an extra hypothesis.
6. `metaplectic_iff_odd_reciprocal_of_root_criterion` combines exact Cartan-integer comparison and the previously proved geometric criterion (type G2 or maximal positive-form root length) to obtain the odd-reciprocal criterion. It assumes that geometric criterion for the given proposition, never the desired parity statement.

No extra root-system assumptions survive beyond the finite crystallographic reduced irreducible hypotheses used by classification. The integer-to-real form comparison only needs the finite crystallographic real root pairing. No new definitions or changes to existing declarations.

## Verification

- Focused normal-kernel compilation passed with no diagnostics; olean emitted.
- All principal markers refer to existing home `unitary_shimura.associated_root_datum_and_cartan_image`.
- Design lint: 16 unrelated findings, none in this module; `tmp/root-pairing-metaplectic-parity-design-lint.log`.
- Audit source: `lean/RootPairingMetaplecticParityAudit.lean`; log: `tmp/root-pairing-metaplectic-parity-axioms.log`.
- No shared catalogue changes, aggregate full build, commit or publication by this worker. Application of the geometric criterion to the original rank-one map belongs to the coordinator's assembly.
All seven public theorem axiom audits passed: only propext, Classical.choice and Quot.sound.
