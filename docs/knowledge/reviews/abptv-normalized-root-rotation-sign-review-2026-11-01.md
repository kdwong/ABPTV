---
agent: independent-statement-proof-alignment-verifier
target:
  node_id: unitary_shimura.normalized_root_rotation_sign
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/normalized_root_rotation_sign.md
decision: accepted
created_at: "2026-11-01"
summary: "The actual projected generators determine the actual compact curves through finite-kernel differential injectivity and one-parameter uniqueness. The semisimple specialization retains its Killing-form and splitting-Cartan hypotheses; the endpoint statement retains both actual memberships."
inputs:
  - docs/knowledge/mdblueprint.yml
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/normalized_root_rotation_sign.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/00_prerequisites/01_lie_groups/one_parameter_subgroups.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_normalization/semisimple_root_normalization.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_normalization/normalized_root_rotation_existence.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_normalization/normalized_root_rotations.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedRootRotationSign.lean
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
  notes: "Source spans are waived by project configuration. The precise sign and endpoint passages following ABPTV equations (4.3) and (4.6) were nevertheless checked. The complete five signatures and proofs, and the bounded semisimple alignment bundle, were read."
generality:
  reviewed: true
  prompt: "Does the curve comparison use actual derivatives, preserve the semisimple restrictions in its root-theoretic application, and avoid asserting the still unproved full root-rotation structure theorem?"
  verdict: "Yes. The generic comparison assumes equality or opposition of the actual projected generators and finite kernel of the actual smooth homomorphism. Its application obtains those alternatives from the existing semisimple result with all finite-dimensional, Killing-form, Cartan, triangularizability, compactness, and Cartan-negation hypotheses visible. The prescribed endpoints are the original curve values in the original inverse-image subgroups."
alignment_review:
  classification: aligned
  declarations_reviewed: 5
proof_verification:
  decision: accepted
  gaps: []
admission: not_performed
---

This review concerns the sign-comparison module written by another author.
It is not an independent review of the one-parameter existence and uniqueness
proof used as a dependency. The source is ABPTV, the discussion following
(4.3), printed p. 710, and the discussion following (4.6), printed p. 711.
The first passage identifies the normalized compact root vector up to sign.
The second states that changing that sign inverts the prescribed root
element. The reviewed result proves the intermediate equality or reversal
of the entire actual compact one-parameter subgroups.

Let $`i:C\to G`$ be the actual smooth homomorphism in the statement. Its
finite kernel gives injectivity of the actual differential $`di_1`$. For two
normalized curves $`\gamma`$ and $`\delta`$, the existing manifold chain-rule
identity gives

$$
di_1(d\gamma_0(1))=\varphi(J),\qquad
 di_1(d\delta_0(1))=\psi(J).
$$

If the two right-hand sides agree, injectivity identifies the actual compact
tangent generators. The already proved uniqueness of smooth one-parameter
subgroups then gives $`\delta=\gamma`$. No infinitesimal action independent of
these actual curves is introduced.

For the opposite-generator case, parameter reversal gives a smooth
one-parameter subgroup $`t\mapsto\gamma(-t)`$. The derivative of the actual
projected reversed curve is the negative of the original derivative. This
is proved by applying the existing derivative-of-reversal theorem to
$`i\circ\gamma`$, using smoothness of the actual composition. Thus the
reversed curve is normalized for $`\psi`$ when $`\psi(J)=-\varphi(J)`$.
The preceding uniqueness argument identifies it with $`\delta`$.
The use of equalities in the tangent model spaces expresses the existing
identity-basepoint identifications; it does not replace the actual manifold
derivative by separately supplied linear maps. The reversal construction
itself is valid under weaker hypotheses, as reflected by its explicit
omission of unused completeness and boundary assumptions.

The specialized theorem obtains the generator alternatives from the
existing normalized-root-homomorphism result. It retains a finite-dimensional
ambient real tangent Lie algebra with nondegenerate Killing form, a Cartan
subalgebra with triangularizable adjoint action, a compact source group,
a finite-kernel actual smooth compact homomorphism, an actual smooth group
automorphism with smooth inverse, and its negation action on that Cartan
subalgebra. Both Lie homomorphisms satisfy the existing normalized predicate
for the same root. No sign alternative is supplied as an additional
hypothesis of this specialization. The node now states these restrictions
explicitly. Cartan positivity is not needed for this comparison of already
given normalized homomorphisms; the separate theorem constructing those
homomorphisms retains its stronger existence hypotheses.

The endpoint comparison uses Ma's original central double cover and the
original inverse-image subgroups. Both memberships at $`\pi`$ are explicit.
Equality of curves gives equality of their prescribed endpoints. Reversal,
together with $`\gamma(-\pi)=\gamma(\pi)^{-1}`$, gives inversion. The last
identity is supplied explicitly in the most general endpoint declaration
and follows immediately from the one-parameter subgroup law in the stated
application. Equality in the inverse-image subgroup is proved through its
actual inclusion into the original covering group. No alternative lift of
the endpoint is substituted.

The formal core is the principal mathematical content. The dependencies
supply the actual normalized predicates, differential injectivity,
one-parameter uniqueness, and semisimple sign alternatives used in the
proofs. The home topic is the canonical
`RepresentationTheory.RealCoveringGroups`. The bounded record
`tmp/abptv-normalized-root-rotation-sign-alignment.txt` resolves the complete
semisimple specialization without placeholders. The other four complete
signatures and proof bodies were read directly, rather than treating
existence of declaration links as alignment evidence.

The focused compiled artifact exists. An independent imported check of all
five public declarations passed with exit code zero; every axiom list is a subset of `propext`, `Classical.choice`, and `Quot.sound`. The check is recorded in
`tmp/abptv-normalized-root-rotation-sign-review-axioms.log`. The
knowledge-base check passed with zero errors and twenty-one inherited placeholder warnings in unrelated declarations. It is recorded in
`tmp/abptv-normalized-root-rotation-sign-review-kb-check.log`.

The result is accepted for its precise stated scope. It proves neither
rank-one integration nor endpoint membership, source periods, or the
semisimple-to-general-reductive comparison. It is therefore not a proof of
the full root-rotation structure theorem. No node admission, status, or
verification metadata was changed by this review.
