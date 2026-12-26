---
agent: independent-definition-proof-reviewer
target:
  node_id: unitary_shimura.lie_group_exponential
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/lie_group_exponential.md
decision: accepted
created_at: "2026-11-01"
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: Does the exponential use the actual uniquely constructed one-parameter subgroup, and are pointwise assertions distinguished from unproved joint smoothness?
  verdict: The definition and all eight principal declarations retain actual tangent derivatives on the original groups. Completeness, Hausdorffness and boundarylessness are explicit. Joint smoothness in the tangent vector is not asserted.
---

# Independent review of the actual Lie-group exponential

The eight declarations in `LieGroupExponential.lean` and the complete
staged entry are accepted. The underlying source is standard Lie theory
used by ABPTV after (4.3), p. 710, and in (4.6), p. 711. The entry correctly
states that ABPTV does not number this general background result separately.

The existing one-parameter subgroup theorem constructs the unique smooth
curve with prescribed actual generator. Its privately chosen representative
defines the exponential by evaluation at one. Uniqueness removes dependence
on any representative. No exponential, curve, or infinitesimal action is
supplied as an additional hypothesis.

For every given smooth one-parameter subgroup, the actual chain rule gives
the generator of its reparametrization $`s\mapsto\gamma(ts)`$. Uniqueness
identifies that curve with the canonical curve for the scaled generator.
Evaluation at one proves the stated characterization. The zero, inverse,
line smoothness, and line subgroup-law assertions follow on the original
group. These conclusions do not assert joint smoothness of the exponential.

Naturality differentiates the actual composite of a smooth homomorphism
and the canonical curve. The identity value of that homomorphism transports
the tangent basepoint explicitly. The resulting actual derivative, rather
than an independently supplied Lie map, is the generator used by target
one-parameter uniqueness. Evaluation at one proves naturality.

The endpoint corollary concerns the original Ma cover, the original
inverse-image compact subgroup, and its actual subtype inclusion. The
one-parameter characterization first identifies the compact curve value
at pi with its compact exponential. Naturality for the actual smooth
inclusion then gives the exponential in the original total covering group.
Real linearity of the actual differential moves the scalar pi through
that differential. The membership proof used by `rootCoverElement` is
retained; no replacement lift or endpoint is chosen.

The proof introduces no group carrier, topology, or independent tangent
operation. All public references and home-node markers match the staged
list. The eight-declaration focused compilation and the imported
axiom/application check passed. Each axiom set is exactly a subset of
`propext`, `Classical.choice`, and `Quot.sound`; no placeholder or additional
axiom occurs. Evidence outside the repository is
`tmp/abptv-lie-group-exponential-compile.log`,
`tmp/abptv-lie-group-exponential-axioms-integration.log`, and the combined
`tmp/root-rotation-continuation-axioms.log`.

The application composes the existing normalized-rotation fields with
the original endpoint and actual inclusion. It does not construct the
root Lie homomorphism, the integration of that homomorphism, or the
membership of the endpoint. The full root-rotation entry remains a
separate theorem goal. This report recommends admission of the stated
definition and its proved comparisons; it performs no admission.
