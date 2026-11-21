# Corollary 13.19: mathematical and Lean verification

Corollary 13.19 is proved under the explicitly accepted analytic
factorization theorem ABPTV (13.12). The owner authorized this assumption
on 20 November 2026. The factorization theorem is not proved in Lean.
It is retained as the theorem hypothesis `hfactor`; no custom axiom is
introduced.

## Mathematical scope

Both cases of (13.20) retain `CompactMultiplicity` and the original
`compactMultiplicityRepresentation`. The linear assertion uses the
ordinary two-pi rotation period and coefficient one. The genuine covering
assertion uses the original smooth rank-one covering homomorphism.
Proposition 13.18 derives its metaplectic coefficient and kernel sign.
No simple-factor identity is assumed.

The first root in the specified list acts first, and all later factors
use the parameter transformed by the preceding coreflections. The ordered
composition is compared with the existing `weylWordOperator` on the
existing `WeylWordRegular` domain. The accepted factorization identifies
the composition with the original standard operator for the selected
Weyl element and reduced expression.

Every complex line through the origin has at most finitely many excluded
points, because its denominators are `1 + t*a`. Equality holds on a
punctured neighborhood of every point of every such line. Every linear
evaluation of the rational product is meromorphic. Continuous ordinary
representatives have equal values, including common removable values of
the product. No ordinary value at a pole is prescribed by inversion at
zero. The continuity hypotheses specify ordinary representatives of the
rank-one meromorphic families, as in Proposition 13.18.

The factorization assumption concerns the standard operators T. Equations
(13.3) instead define the ordered Weyl products A and A-tilde. The latter
definitions suffice for Lemma 13.7; they do not prove (13.12).

## Formal verification

The complete first draft was preserved before checking in
`lean/tmp/cor1319/draft/`. The final complete proof is
`lean/tmp/cor1319/Complete.lean`, and the mathematical proof is
`lean/tmp/cor1319/proof.md`.

Both contributing sources passed focused checks with Lean 4.33.0:

- `IntertwinerWordOperators.lean`;
- `PetiteIntertwinerProducts.lean`.

The complete proof also passed a separate joint check. All eleven
transitive-axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`. There are no admitted proofs or custom axioms in the new
declarations or their dependencies. These axiom reports do not discharge
the explicitly quantified analytic hypothesis `hfactor`.

The exact successful checks and source hashes are recorded in
`lean/tmp/cor1319/verification.json`. The inherited Proposition 13.18,
Lemma 13.13, and Weyl-operator source hashes agree with their earlier
successful verification records. All new Lean lines have at most 100
characters. The checks use a separate directory and preserve other work.

The default project root includes both sources through
`RealCoveringGroups.lean`. A complete project `lake build` has not been
run. No commit or remote publication is asserted.

## Review

The result entry and the paper entry both state the accepted analytic
assumption. The design review found 50 pre-existing findings and none in
the two new sources. Reference and mathematical rendering checks are
retained in `lean/tmp/cor1319/blueprint.log`, `blueprint-review.json`, and
`math-render-review.json`.

The source is [ABPTV, Corollary 13.19 and (13.20)](https://math.mit.edu/~dav/shimurav3.pdf#page=41),
journal page 741. The accepted factorization is (13.12), journal page 739.
