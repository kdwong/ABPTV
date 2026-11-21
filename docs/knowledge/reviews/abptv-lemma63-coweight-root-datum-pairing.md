# Coweight root-datum Cartan-integer comparison

Date: 2026-11-12

`CoweightRootDatumPairing.lean` proves that the existing root datum on an intermediate coweight lattice has exactly the original rational root pairing's integral Cartan integers, on the same root indices.

The hypotheses are precisely the existing construction prerequisites (rational root system, finite intermediate cocharacter lattice, and its two inclusions), together with crystallographic integrality. The first theorem states equality of the constructed datum's evaluation on its actual roots and coroots with `P.pairingIn ℤ`. It follows by injecting integers into the rationals, applying `cast_rootOnCoweightLattice`, and using the original root pairing's `algebraMap_pairingIn`. The second theorem derives equality of the datum's `pairingIn ℤ` itself.

No pairing preservation is assumed, no new object is defined, and no existing declaration is modified. This supplies the rational P to constructed D step; comparison of D with the original real root system is separate.

Focused normal-kernel compilation passed with no diagnostics and emitted the olean. Design lint reports 16 unrelated findings and none in this module (`tmp/coweight-root-datum-pairing-design-lint.log`). Audit source is `lean/CoweightRootDatumPairingAudit.lean`, with output in `tmp/coweight-root-datum-pairing-axioms.log`.

No shared catalogue updates, full build, status promotion, commit or publication by this worker.
Both theorem axiom audits passed: only propext, Classical.choice and Quot.sound.
