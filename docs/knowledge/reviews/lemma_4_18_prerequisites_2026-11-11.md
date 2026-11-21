---
agent: codex
decision: accepted
target:
  - node_id: unitary_shimura.maximal_torus_lie_centralizer
  - node_id: unitary_shimura.highest_weight_tested_roots
---

# Prerequisites for Lemma 4.18, 11 November 2026

The torus-centralizer proposition and its fundamental-Cartan corollary
are proved under their stated hypotheses. The imaginary-root test set
is formalized, together with finiteness, independence of the auxiliary
ambient base, and invariance under Cartan normalizers commuting with
the involution.

The torus proposition uses the image of the differential of the actual
smooth subgroup inclusion. The subgroup has its subspace topology.
Maximality among closed connected abelian subgroups suffices, and the
ambient linear realization is required only to have finite kernel.
The fundamental-Cartan corollary retains the injectivity and fixed-range
conditions on the prescribed Lie homomorphism, the prescribed inverse-image
Cartan, and the semisimple ambient Lie algebra.

The test set uses the original Cartan roots, their root spaces and canonical
coroots. The exceptional cases are type \(B_n\) with \(n\geq2\) odd and
type \(G_2\). All other components use noncompact long imaginary roots and
compact strictly short imaginary roots. Both signs are retained, lengths
are compared only within one component, and the auxiliary ambient base
is independent of the compact positive base specifying a highest weight.
The definitions have been compared directly with their formal expressions;
no equivalent substitute has been introduced.

All fifteen linked declarations were examined using Lean with ordinary
kernel checking. Their transitive axiom lists contain only `propext`,
`Classical.choice`, and `Quot.sound`. Existing successful source checks
were confirmed against the current sources and their full recursive
dependency records. The independent examination guarded 1,716 inputs;
none changed during verification. The source SHA-256 values are
`ad4092ac953b1cf1809f0a7497302076fed8913269c6edf74df121413424e2f8`
for `MaximalTorusLieCentralizer.lean` and
`f5d5666bcf62ab822dadaeac7af15282353d9feff3e269bfa227b3e4b1908fb4`
for `HighestWeightTestedRoots.lean`.

The exact checks, declaration types, axiom lists and dependency records
are retained in `tmp/lemma-418-prerequisites-20261111/` in the enclosing
ABPTV directory. The formal sources and their statements are unchanged.
The existing design-ledger decisions for these two constructions are
preserved. The mathematical entries now specify the topology and tangent
notation explicitly, and the definition entry uses the kind-appropriate
verification field.

The fifteen declarations in the present goal are verified, with zero
unverified and zero newly proved declarations. A separate re-examination
of the broader fixed set of 193 declarations initially confirmed all 193;
the final count is 180 verified and thirteen requiring renewed dependency
verification. None of the 1,716 inputs of the present examination changed,
so that separate change does not affect these fifteen declarations.
No broader verification claim is made here. The present goal has no
remaining mathematical obligation.

The knowledge check reports zero errors, and the reverse-reference check
reports zero cross-mismatches. Neither reports a warning concerning the
two entries. The design check reports sixteen existing findings outside
the two formal sources; neither formal source was changed. No complete
project check, commit or remote publication is asserted by this record.

Both mathematical pages were regenerated in an isolated local preview
and inspected. Their formulas render without errors: 35 mathematical
expressions on the torus page and 36 on the test-set page. The saved
progress page was regenerated from the existing dated progress entry.
