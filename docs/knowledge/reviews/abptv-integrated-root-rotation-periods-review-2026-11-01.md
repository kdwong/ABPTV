---
agent: independent-statement-proof-alignment-verifier
target:
  node_id: unitary_shimura.integrated_root_rotation_periods
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/integrated_root_rotation_periods.md
decision: accepted
created_at: "2026-11-01"
summary: "The actual differential comparison identifies the prescribed curve with the image of the constructed source lift. Source periods and the connected-source square then give the stated endpoint and spectral consequences; integration of the rank-one maps remains an explicit separate obligation."
inputs:
  - docs/knowledge/mdblueprint.yml
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/integrated_root_rotation_periods.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/rank_one_rotation_lift.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/connected_rank_one_rotation_period.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/03_coverings_and_periods/rank_one_cover_endpoint.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/03_coverings_and_periods/rank_one_cover_factorization.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/00_prerequisites/02_representations/periodic_compact_spectrum.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/03_coverings_and_periods/metaplectic_roots.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/IntegratedRootRotationPeriods.lean
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MetaplecticRootRotationPeriods.lean
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
  notes: "Source spans are waived by project configuration; the actual order and spectral passages on ABPTV pp. 711-712 were nevertheless checked. All twelve complete source signatures and proof bodies were read."
generality:
  reviewed: true
  prompt: "Are the source lift and its periods constructed, rather than assumed, while the actual rank-one homomorphisms, actual derivatives, endpoint membership, and smooth-descent hypotheses remain explicit?"
  verdict: "Yes. The first seven assertions apply to supplied actual commuting maps and derive the base-curve identity from actual derivatives. The connected-source refinement uses the proved nontrivial source square. Smooth nonfactorization is the existing literal predicate on the actual matrix SL2 carrier. No existence of the integrated maps, compatible smooth structures, or endpoint membership is inferred."
alignment_review:
  classification: aligned
  declarations_reviewed: 12
proof_verification:
  decision: accepted
  gaps: []
admission: not_performed
---

This review concerns the two period modules written by another author. It
reviews their statements, proof bodies, and use of the dependencies. It is
not an independent review of the complete source-lift or connected-cover
construction. The source is ABPTV, equations (4.6)-(4.7) and the following
order discussion, printed p. 711, and the spectral paragraph preceding
Remark 4.10, printed p. 712.

The source and target are the original central double covers. The source
rotation is the explicit matrix rotation in the existing real special
linear group; its identity-based lift is the previously constructed unique
continuous covering lift. The curves $`t\mapsto p(\gamma(t))`$ and
$`t\mapsto f(R(t))`$ are actual smooth one-parameter subgroups of the given
Hausdorff boundaryless real Lie group. The commuting square, the actual
subgroup laws, and equality of their actual derivatives at zero give
identity of the projected curves by one-parameter uniqueness. The existing
covering-lift theorem then identifies the original curves in the original
total covering group. A global base-curve identity is not an assumption.
No smooth structure on the source matrix group is needed for these first
comparison and period assertions: smoothness is imposed directly on the
two actual projected curves.

The four-pi identity is obtained by applying $`F`$ to the constructed source
lift at $`4\pi`$. It does not require connectedness of the source double
cover. For a supplied group factorization $`F=\Psi\circ q`$, the two-pi
identity uses $`q(\eta(2\pi))=R(2\pi)=1`$. The factor need not be smooth or
continuous for this group identity. The two endpoint-power statements
retain the explicit membership at $`\pi`$ in the original inverse-image
subgroup and use the actual one-parameter subgroup law. They prove powers
equal to the identity, rather than an unproved assertion of exact order.

For the spectral consequences, the representation is the existing smooth
finite-dimensional complex representation, and the operator is its
existing actual imaginary differential evaluated on the existing compact
tangent generator. Smoothness of the original curve for the given subgroup
manifold is explicit. The previously proved periodic-spectrum theorem is
applied to the derived period. It gives half-integral eigenvalues in
general and integral eigenvalues in the factoring case. No eigenvalue
restriction, period, or separately supplied infinitesimal representation
is assumed.

The five further declarations require connectedness of the source when
transporting its nontrivial square. The proved connected rank-one period
theorem gives $`\eta(\pi)^2=z_q`$. The actual curve comparison and the group
homomorphism law give

$$
\gamma(\pi)^2=F(z_q).
$$

The corresponding prescribed-element statement uses that same underlying
value and the original membership proof. It assumes neither this source
square nor the desired target square.

Under the displayed compatible smooth structures, actual local
diffeomorphism hypothesis on $`q`$, and actual smoothness of $`F`$, the
existing smooth-factorization theorem identifies $`F(z_q)=\epsilon`$ with
literal metaplecticity and $`F(z_q)=1`$ with its negation. The two square
biconditionals follow by substituting the proved target square. The final
nonmetaplectic-period assertion obtains a genuine smooth factor from the
negation of the existing nonfactorization predicate and applies the
already proved group-factor period theorem. It does not assume a period
or a kernel-image equality. Connectedness is correctly omitted in this
last conclusion. The factorization dependency is therefore a genuine
logical dependency of the expanded node.

The formal core is the principal content, and all nonstandard objects are
defined in the body or its logical dependencies. In particular, the
connected-source comparison, prescribed endpoint, source lift, literal
metaplectic predicate, and actual representation differential retain their
existing meanings. The home topic is the canonical
`RepresentationTheory.RealCoveringGroups`. The bounded comparison record
and the complete source, including section assumptions, were examined;
declaration links alone were not regarded as alignment evidence.

Both focused compiled artifacts exist. The independent imported check of
all twelve public declarations passed with exit code zero, and every
axiom list is a subset of `propext`, `Classical.choice`, and `Quot.sound`.
Its complete record is
`tmp/abptv-integrated-root-periods-review-axioms.log`. The bounded records
are `tmp/abptv-integrated-root-periods-alignment.txt` and
`tmp/abptv-metaplectic-root-periods-alignment.txt`. The deterministic
knowledge-base check passed with zero errors and twenty-one inherited
placeholder warnings in unrelated declarations; its record is
`tmp/abptv-integrated-root-periods-review-kb-check.log`.

The twelve assertions are accepted for their stated conditional scope.
They do not construct the rank-one maps, derive their differential
comparison from the algebraic data, construct compatible smooth structures,
or prove the actual endpoint membership through the algebraic-coroot
comparison. They do not prove that a factoring endpoint is nonidentity;
its square equal to one gives order dividing two. Consequently this node
is not a proof of the full root-rotation structure theorem. No admission,
status, or verification metadata was changed by this review.
