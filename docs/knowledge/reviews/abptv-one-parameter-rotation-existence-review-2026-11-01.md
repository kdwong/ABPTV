---
agent: independent-statement-definition-proof-reviewer
created_at: "2026-11-01"
targets:
  - unitary_shimura.one_parameter_subgroups
  - unitary_shimura.normalized_root_rotation_existence
compiler_status: not-verified-by-this-reviewer
---

# Independent review of one-parameter and normalized-rotation existence

The complete current sources of `SmoothOneParameterSubgroups.lean` and
`NormalizedRootRotationExistence.lean`, their staged entries and all seven
listed public declarations were inspected. Neither module was authored by
this reviewer. This review compares the statements and complete proofs;
compilation, axiom inspection, and admission remain separate. No node
verification or status is changed here.

## Smooth one-parameter subgroups

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.one_parameter_subgroups
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/one_parameter_subgroups.md
decision: accepted
statement_decision: accepted
proof_decision: accepted
lean_source_alignment_decision: aligned
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Is the one-parameter subgroup constructed from the actual tangent vector, without assuming a curve or exponential, with its full smoothness and uniqueness proved?"
  verdict: "Yes. Existence assumes a Hausdorff boundaryless real Lie group with complete normed model space, and constructs a global smooth curve from the actual left-invariant field. Uniqueness needs no completeness assumption. The discrete-kernel and finite-kernel differential corollaries retain source completeness and do not impose unnecessary completeness on the target."
```

**Existence.** The proof applies existing local integral-curve existence
to `mulInvariantVectorField X` at the identity. The left-translation
derivative is computed by the actual manifold chain rule, proving that
left translation preserves this same invariant field. Translating the
local curve therefore supplies a common existence interval at every
group element. The existing uniform-time theorem constructs a global
integral curve. Comparing its time translate with its left translate by
integral-curve uniqueness proves the group law. No input curve or input
exponential supplies the asserted existence.

**Full smoothness.** The proof establishes that the actual invariant
field is smooth of every order by expressing it through the tangent map
of the actual multiplication map. In each actual chart it writes the
integral-curve equation using `tangentCoordChange`. On a closed time
interval inside the chart neighborhood, the ordinary differential-equation
regularity theorem proves every finite order of differentiability.
The manifold criterion `contMDiffAt_infty` then gives the asserted smooth
curve. Smoothness is therefore proved, rather than inferred merely from
the initial continuously differentiable integral curve.

**Uniqueness and differential injectivity.** Differentiating the actual
one-parameter subgroup identity shows that any supplied smooth subgroup
curve solves the same left-invariant equation determined by its actual
derivative at zero. Integral-curve uniqueness proves equality of curves
with the same derivative. For a smooth homomorphism whose differential
kills $`X`$, the constructed curve projects to the constant subgroup by
this uniqueness theorem. It consequently takes values in the original
kernel with its inherited topology. A continuous map from the connected
real line to a discrete space is constant; differentiating gives $`X=0`$.
A finite kernel is discrete because the source is Hausdorff. This proves
injectivity of the actual differential, without replacing it by a given
linear map or assuming a Lie-algebra identification.

**Correspondence.** The four public references match exactly: uniqueness
from equal actual generators, existence and uniqueness for every actual
generator, and the discrete- and finite-kernel corollaries. The body
states all completeness, Hausdorff, and boundary assumptions explicitly.
The source locator identifies the ABPTV application; the general
one-parameter theorem is proved here, not attributed verbatim to ABPTV.
The actual curve and tangent notions are defined in the entry or its
declared dependency. Gate 5 rests on inspection of the definitions and
proofs, not on link presence or an assumed compiler result.

## Normalized root rotations

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.normalized_root_rotation_existence
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/normalized_root_rotation_existence.md
decision: accepted
statement_decision: accepted
proof_decision: accepted
lean_source_alignment_decision: aligned
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Does the proof construct the actual normalized curve from the actual compact differential, without assuming that curve or its periods?"
  verdict: "Yes. The general statement assumes membership of the desired tangent vector in the actual differential image and a smooth finite-kernel homomorphism. It constructs the curve and proves uniqueness. The finite-kernel restriction is deliberate for the covering application; discreteness suffices in the underlying differential theorem. The final specialization uses the existing normalized-root-homomorphism predicate without an ambient Killing-form assumption."
```

Membership in the actual differential range supplies a preimage tangent
vector $`X`$. The preceding theorem constructs its smooth one-parameter
subgroup in the actual source group. The actual chain rule, with the
identity initial value, proves the required projected derivative. If
another curve has that projected generator, injectivity of the actual
finite-kernel differential identifies its tangent generator with $`X`$;
one-parameter subgroup uniqueness then identifies the entire curve.

The private equalities explicitly typed in the real model spaces record
the existing tangent-coordinate identifications and the equality
$`\gamma(0)=1`$. They do not assume another derivative or another curve.
Source completeness, boundarylessness, and Hausdorffness are retained.
The general projected-generator statement requires no completeness of
the target model space; the corollaries impose it when using the actual
tangent Lie bracket and Lie homomorphism.

The second public theorem applies this result to the actual vector
$`\varphi(J)`$ and the existing `IsNormalizedRootRotation` predicate.
The third applies it to an existing `IsNormalizedRootHom`; that predicate
supplies smoothness of the actual compact map and membership of
$`\varphi(J)`$ in its actual differential range. It does not contain a
curve, so this is a genuine existence theorem for the curve. The finite
kernel is a separate explicit assumption; it is not inferred from the
normalized Lie homomorphism. Compactness and finite-dimensional ambient
scope in this last specialization agree with the earlier predicate.

The three final references match these three statements. Their actual
maps, scalar fields, root indices, and derivatives agree with the staged
entry. The declared dependencies supply all specialized notions, and
the cited equations (4.3)–(4.6) locate the intended ABPTV application.

## Exact remaining limitations

These two entries prove existence and uniqueness of smooth one-parameter
subgroups and, under the stated differential-image condition, normalized
root rotations. They do not construct the rank-one Lie homomorphism,
prove that the actual compact differential range is the full Cartan fixed
Lie subalgebra, or identify the general reductive derived Lie algebra.
They also do not construct integrated rank-one group homomorphisms,
prove endpoint membership $`\gamma(\pi)\in\widetilde M`$, or establish
any period or metaplectic classification. In particular, neither entry
is a proof of the full root-rotation structure theorem.
