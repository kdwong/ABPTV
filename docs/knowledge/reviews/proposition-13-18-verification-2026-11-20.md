# Proposition 13.18: mathematical and Lean verification

Proposition 13.18 is proved on the actual compact Cartan multiplicity space.
The complete Lean proof is `lean/tmp/prop1318/Complete.lean`. The mathematical
proof is `lean/tmp/prop1318/proof.md`. The initial drafts are preserved in
`lean/tmp/prop1318/draft/`.

## Mathematical scope

The proof retains `CompactMultiplicity` and its existing Weyl representation
`compactMultiplicityRepresentation`. The comparison with the subgroup
restriction leaves the underlying linear maps unchanged. The quarter action
is therefore the original action of Definition 10.5, rather than an unrelated
involution with the same eigenvalues.

Periodic spectral decomposition proves that the original rotation-character
spaces span the compact representation. Comparison with the imaginary
differential gives the petite bound on each nonzero weight. Endpoint
equivariance excludes all incompatible weights. The only contributing
absolute weights are consequently zero and two in the nonmetaplectic case,
or one half and three halves in the genuine metaplectic case. Their quarter
signs are derived directly from the original conjugation formula. These
statements include arbitrary multiplicities.

The normalized integral and scalar identities of Lemma 13.13 then give the
full positive-real operator formula. Meromorphic uniqueness proves equality
after every evaluation on punctured neighborhoods of all parameters. The
standard family is specified by its existing analytic definition, namely
meromorphy and continuation of the normalized integral. No scalar formula
is included among the assumptions on that family.

For the original double cover, the literal smooth rank-one map determines
the two-pi value. The proved smooth-factorization criterion identifies its
kernel image with the identity or the distinguished target kernel element.
Genuineness then gives the required negative action. Thus the metaplectic
distinction is derived from the original definition of metaplecticity.

The rational factor supplies the ordinary representative away from its
displayed denominator. Any continuous representative has the same value
there. Substitution on the reflection eigenspaces gives all three scalars
in Proposition 13.18. The proof does not prescribe arbitrary isolated values
of meromorphic functions. Corollary 13.19 still requires its separate
factorization theorem.

## Lean verification

All four supporting sources passed focused checks with Lean 4.33.0 in the
project's Lake environment:

- `PetiteRankOneWeights.lean`;
- `PetiteRankOneFormula.lean`;
- `CompactPetiteSimpleIntertwiner.lean`;
- `OriginalPetiteSimpleIntertwiner.lean`.

The complete 754-line proof also passed a separate joint check. All eleven
principal transitive-axiom reports contain only `propext`, `Classical.choice`,
and `Quot.sound`. There are no admitted proofs or custom axioms in their
dependencies. Each current source hash agrees with its successful check.
The inherited Lemma 13.13 and Weyl-operator sources also agree with their
existing verified hashes.

The complete report is `lean/tmp/prop1318/Complete.log`; the exact source
hashes and successful check records are in `lean/tmp/prop1318/verification.json`.
Lean reports unused-variable and tactic-style warnings, with no errors.
All new Lean lines have at most 100 characters.

The default project root imports all four sources through the original-cover
assertion. Verification used a separate directory and preserved other ongoing
work. A whole-project `lake build` has not been run. No commit or remote
publication is asserted.

## Mathematical references

The supporting entry is
`docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/03_positivity/petite_simple_intertwiner.md`.
The paper entry and progress record distinguish the completed Proposition 13.18
from the still outstanding Corollary 13.19.

The design review found 50 pre-existing findings and none in the four new
sources. The local reference and mathematical rendering results are recorded
in `lean/tmp/prop1318/blueprint.log`, `blueprint-review.json`, and
`math-render-review.json`.

The source is [ABPTV, Proposition 13.18 and equation (13.17)](https://math.mit.edu/~dav/shimurav3.pdf#page=40),
author-preprint pages 40–41, journal pages 740–741.
