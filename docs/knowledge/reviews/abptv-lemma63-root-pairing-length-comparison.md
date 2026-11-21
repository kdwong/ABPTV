# Root-length and G2-type comparison for ABPTV Lemma 6.3

Date: 2026-11-12

## Exact scope

`RootPairingLengthComparison.lean` takes a crystallographic rational root pairing P, a crystallographic real root pairing Q, a bijection e of their root index sets, and equality of every corresponding integral root-coroot pairing. It derives:

1. Equality of canonical squared root lengths after the rational-to-real cast.
2. Equality of the real normalized ratio with the existing `relativeRootLength P long i`.
3. Equivalence of maximal-root conditions.
4. Equivalence of all relative lengths being one.
5. Equivalence of type G2, assuming the existing reduced and irreducible hypotheses for both pairings.

The first four use finite root indexing; the relative-length statements also use P.IsRootSystem required by the existing definition. No type or length preservation is assumed.

## Proof

Mathlib defines the canonical RootForm as the sum of products of evaluations against all coroots. On a root, this is the sum of squares of its Cartan integers. Reindex by e and use integral pairing preservation and the rational-to-real ring map. Division and order preservation give normalized lengths and maximality. Type G2 is detected by a pair of roots with Cartan integer minus three, so the index bijection transports its witness in both directions.

This is a genuine cross-field comparison, not a fabricated same-field equivalence. The construction of e and proof of integral pairing compatibility for the original group are independent obligations handled separately.

## Verification

- Focused ordinary Lean compilation passed with no diagnostics and emitted its olean.
- No new definitions, `sorry`, custom axioms, or changes to existing declarations.
- Five principal declarations use existing home node `unitary_shimura.associated_root_datum_and_cartan_image`.
- Design lint has 16 unrelated findings and none in this module. Log: `tmp/root-pairing-length-comparison-design-lint.log`.
- Transitive axiom audit source: `lean/RootPairingLengthComparisonAudit.lean`; output: `tmp/root-pairing-length-comparison-axioms.log`.
- No shared catalogue changes, full build, paper-level status promotion, commit or publication by this worker.
All five public theorem axiom audits passed: only propext, Classical.choice and Quot.sound.
