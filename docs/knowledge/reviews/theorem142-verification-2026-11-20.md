# Theorem 14.2: verification of the deduction

On 20 November 2026 the complete proof of Theorem 14.2 was checked after the
complete first mathematical and Lean drafts had been preserved. The conclusion
includes both unitarity implications and bijectivity of the theta restriction
on the supplied spherical and specified pseudospherical distinguished families.
Every complex parameter is allowed.

Lemma 14.1 and Facts 0(a), 0(b), 1, and 2 are explicitly admitted. The owner
also authorized admission of Adams–Barbasch's induction principle, Li's
stable-range and low-rank theorems, Przebinda's character correspondence,
and the joint-harmonics comparison. Their statements remain named hypotheses;
their proofs and the oscillator and wavefront-set constructions are not claimed.
The distinguished families retain their usual signed-permutation parametrization.

The auxiliary rank equality is proved using only the stated real-coordinate
bounds and the multiset equality of coordinate squares. The proof retains
repeated coordinates, zero coordinates, arbitrary nonreal coordinates, and
auxiliary rank zero. Signed-coordinate equivalence is defined independently
before its equivalence with equality of square multisets is proved.
Unitarizability is the existing invariant positive definite Hermitian form
condition, transported through joint isomorphisms before descent to classes.

Both new Lean sources, the three immediate supporting sources, and the
complete proof passed. All seven transitive axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`; none contains `sorryAx`
or a custom axiom. The detailed record is
`lean/tmp/theorem142/verification.json`. The original drafts remain in
`lean/tmp/theorem142/draft/`, and the mathematical proof is
`lean/tmp/theorem142/proof.md`.

The design review retained the existing mathematical objects, the topic
placement, the prescribed conversion glossary, and the exact admitted scope.
The initial project-wide design report had 50 pre-existing findings and none
in the touched mathematical sources. No commit, remote publication, or
whole-project Lean build is claimed. Knowledge, reverse-reference, and local
blueprint checks are recorded separately after the final documentation changes.

The owner's additional correction is recorded: Theorem 13.10 is an accepted
paper input (unproved), with the same status as Theorem 13.23. The verified
foundations for invariant forms and radical quotients do not constitute a
proof of that admitted theorem.
