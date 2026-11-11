---
agent: independent-statement-definition-proof-reviewer
created_at: "2026-11-01"
target:
  node_id: affine_group_schemes.real_points_closed_immersion
  path: docs/knowledge/staged/AlgebraicGroups.AffineGroupSchemes/real_points_closed_immersion.md
decision: accepted
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Is affineness imposed only where needed, and are the actual point carrier and topology retained?"
  verdict: "Only the target is assumed affine. Source affineness follows from the closed immersion. The morphism need not preserve multiplication; the group structures occur because the existing real-point interface retains them."
---

# Review of closed immersions on actual real points

The reviewer inspected the complete `RealPointsClosedImmersion.lean`
source and the corresponding mathematical entry, independently of the
source author. The five principal assertions match the entry's zero-locus,
closed-image, embedding, closed-embedding, and closed-subgroup statements.

For an actual closed immersion into an affine target, the source obtains
affineness and surjectivity of pullback on global functions from Mathlib's
existing closed-immersion theorem. The private factorization lemma constructs
the actual scheme morphism from a ring-map factorization through that
surjection and proves its composition equality via the affine spectrum
adjunction. The over-base equality then follows from the original point's
over-base equality. Thus the zero-locus implication does not merely produce
a homomorphism on independently supplied coordinates.

The image is the intersection of zero loci of the actual kernel elements.
Each evaluation is continuous for the existing regular-function topology,
so this image is closed. For the embedding assertion, a fixed preimage of
each global function on the source is chosen under the surjective pullback.
Evaluation of these fixed functions is continuous. Its composition with
the actual point inclusion equals the source evaluation map. The latter is
an embedding in the affine case, giving the required induced topology and
injectivity. No continuity of a choice of algebraic presentations is assumed.

The final subgroup assertion specializes this same range theorem to the
actual inclusion of the existing subobject. Its point group and topology
are those of the original ambient group object, with the original group
law. Neither smoothness nor finite type is required. The source explicitly
does not construct an analytic atlas.

All five semantic gates pass, with the source gate waived under the stated
project policy for this self-contained elementary proof. The definition
of the regular-function topology and the subgroup construction are genuine
dependencies. The narrower group-scheme carrier scope is deliberate and
is not advertised as a generalization of the existing point interface to
all schemes. The compiler and axiom results are separate evidence in the
continuation verification record. Admission is left to the referee.

The additional canonical `baseChangeSubgroupIso` in the existing subgroup
source was also checked: it is precisely `Subobject.underlyingIso` for the
mapped inclusion, using the already proved preservation of monomorphisms.
Its new mathematical sentence in the older node records that same
representative comparison. No new group-scheme carrier is introduced.
