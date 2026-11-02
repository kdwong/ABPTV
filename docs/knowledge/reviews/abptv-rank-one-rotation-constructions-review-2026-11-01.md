---
agent: independent-statement-proof-reviewer
targets:
- unitary_shimura.rank_one_rotation_lift
- unitary_shimura.connected_rank_one_rotation_period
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
  prompt: Are the actual rotation and its lift constructed, and is the nontrivial two-pi value proved without an assumed period or covering classification?
  verdict: The actual matrix curve and identity-based lift are constructed. The four-pi period needs only the given topological double cover and its original kernel. The sharp two-pi value additionally uses connectedness of its original total group, proved Iwasawa coordinates, and lifting uniqueness. Cover existence and Lie integration are not asserted.
---

# Independent review of the rank-one rotation constructions

The complete two source modules, the fifteen and four public declarations,
and both staged entries have been read and are accepted in their stated
scope. ABPTV discusses the source rotations and orders after (4.7), p. 711.
The matrix generator is the one used in (4.3), p. 710. Neither entry claims
a separate ABPTV theorem number.

The rotation is the literal determinant-one matrix in Ma's original real
special linear group, with its original topology. Its determinant,
subgroup law, special values and continuity follow from the actual entries
and trigonometric identities. Differentiating the entries gives the
underlying matrix of the existing `sl2CompactGenerator`. This is correctly
stated as an ambient matrix derivative, not as a tangent Lie isomorphism.

The simply connected real line supplies the unique continuous lift through
the given actual covering projection, based at one. Covering-lift uniqueness
compares its time translate with its left translate and proves the subgroup
law. Its two-pi value projects to one and therefore is either one or the
original distinguished kernel element. Squaring proves the four-pi period.
No lift curve or period is supplied in these proofs.

For the sharp two-pi value, suppose that value is one. The actual lift
descends continuously to the existing angle circle: continuity follows
from the matching endpoint values and the existing quotient theorem.
The representative formula, the existing homeomorphism to `Circle`, and
the actual rotation comparison identify its projection with the actual
circle rotation. The diagonal and unipotent curves admit identity-based
continuous lifts from the simply connected real line. Composing these
lifts with the proved actual Iwasawa coordinates produces a global
continuous section of the original covering projection.

The general no-section theorem is independently valid even with a merely
preconnected total space. Compare its identity map with the section
composed with the projection. The maps have the same projection and agree
at the section value over one. Lifting uniqueness makes them equal. Their
values at one and at the distinguished nonidentity kernel element then
contradict that nonidentity. Thus the constructed two-pi value is the
distinguished kernel element. The subgroup law gives the pi square and
fourth power. The contrary period appears only inside this contradiction,
not as a theorem hypothesis.

All nineteen principal declarations compile, and their imported axiom
checks use only `propext`, `Classical.choice`, and `Quot.sound`. The actual
matrix-derivative import also passes together with the existing complete
topic umbrella. The completed records outside the repository are
`tmp/abptv-rank-one-rotation-lift-final-axioms.log`,
`tmp/abptv-rank-one-rotation-lift-derivative-compile.log`, and
`tmp/abptv-connected-rank-one-period-axioms.log`. The combined
eighty-one-declaration imported check also passes.

The exact declaration lists and node markers match their homes in the
canonical topic. No replacement group, supplied monodromy, proof
placeholder, or additional axiom occurs. The existing circle quotient is
used inside a proof; it does not redefine the matrix group.

Construction of the connected cover itself, its compatible smooth
structure, integration of the root Lie homomorphisms, and the algebraic
coroot comparison giving endpoint membership remain separate obligations.
In particular, the positive diagonal tangent comparison alone does not
establish the assertion at the other real diagonal component containing
minus the identity. This review recommends admission of the stated
constituents and performs no admission.
