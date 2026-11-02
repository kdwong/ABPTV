---
agent: independent-statement-definition-proof-reviewer
created_at: "2026-11-01"
targets:
  - unitary_shimura.smooth_locally_finite
  - unitary_shimura.harish_chandra_modules
compiler_status: not-verified-by-this-reviewer
---

# Independent review of the Harish-Chandra-module foundations

The complete current sources of `SmoothLocallyFinite.lean` and
`HarishChandraModules.lean`, their two staged entries, and the relevant
existing norm-transport and module-restriction definitions were inspected.
This review applies the mdblueprint node-review instructions and all five
semantic gates. The mathematical predicates are reviewed in their final
finite-kernel formulation. Compilation is being checked separately by
the parent agent; this report does not certify compilation or axioms.

The deterministic knowledge check returned zero errors and 22 warnings,
concerning the dirty working tree and inherited proof placeholders. Its
output is retained in `tmp/abptv-harish-chandra-review-check.log` outside
the repository. Both entries use the canonical topic
`RepresentationTheory.RealCoveringGroups`.

## Smooth local finiteness and admissibility

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.smooth_locally_finite
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/smooth_locally_finite.md
decision: accepted
definition_decision: accepted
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
  prompt: "Does the construction retain the original vector space and operations, and are smoothness and derivatives independent of finite coordinates?"
  verdict: "Yes. Finite coordinates supply an auxiliary norm on an existing invariant subspace. The original addition and both scalar actions are retained. Comparison with arbitrary finite-dimensional compatible norms proves invariance of both smoothness and the actual orbit derivative. No topology is imposed on the entire module."
```

**Literal local-finiteness conditions.** `IsLocallyFinite` quantifies
existing `Subrepresentation` objects of the specified complex
representation. For each vector it requires membership in one such
subrepresentation and `Module.Finite` over the complex field. This is
exactly containment in a finite-dimensional invariant complex subspace.
`IsSmoothLocallyFinite` retains that entire condition and additionally
requires smooth orbit maps for every vector of the chosen subspace.
It does not replace local finiteness by a property of traces, weights,
or a separately chosen finite representation.

**Auxiliary norms and preservation of operations.** The private
`finiteNorm` uses the existing finite-basis equivalence and Mathlib's
`NormedAddCommGroup.induced`. This induces a norm using an additive
embedding; it retains the original additive group. `finiteNormedSpace`
uses `NormedSpace.induced` along the same complex-linear equivalence,
therefore retains the original complex scalar action. The real normed
structure explicitly includes the existing `Module ℝ W`; its norm bound
is proved from the complex scalar bound and the compatible restriction
of scalars. It does not impose a second unrelated real action.

The coordinate space occurs only inside these private constructions.
The public predicates concern the actual invariant subspace. The private
`finiteNorm_eq_moduleTopology` identifies the induced topology with the
existing canonical finite-dimensional module topology. No norm or
topology on the entire possibly infinite-dimensional representation is
introduced.

**Smoothness independence.** The theorem
`isSmoothFiniteRepresentation_iff_contMDiff` compares the chosen realization
with an arbitrary finite-dimensional normed complex vector space and
an arbitrary complex-linear equivalence to it, with the compatible real
scalar actions. Restricting that equivalence to real scalars gives a
continuous real-linear equivalence; it and its inverse are smooth.
Composition in both directions proves exactly the asserted equivalence.
In particular, using the identity linear equivalence between two norms
on the same vector space proves independence of the auxiliary norm,
including the norm arising from another finite basis.

**Derivative independence.** `finiteOrbitDerivative` is the actual
manifold derivative at the identity of the specified orbit map. Its
value is in the actual invariant subspace, not in a coordinate vector
space. `finiteOrbitDerivative_map` applies the manifold chain rule to
postcomposition by the continuous real-linear equivalence associated
to any complex-linear identification. The derivative of that linear
equivalence is the same linear map. This proves the displayed transport
identity for derivatives, not merely continuity or smoothness. The
smoothness hypothesis supplies the differentiability used in the chain
rule. With an identity identification this gives derivative independence
of compatible norms, as required by the later compatibility condition.

**Compact multiplicities.** `IsAdmissible` quantifies existing `FDRep`
objects and requires smoothness and irreducibility before asking that
their existing `Representation.IntertwiningMap` space into the given
representation be finite dimensional. These are the ordinary complex
linear intertwiners commuting with the compact action. This tests smooth
compact types; it does not inadvertently include discontinuous abstract
representations of the underlying group. Smooth local finiteness remains
a separate condition, exactly as the written entry says.

**Gates and references.** The entry gives the literal definitions as
its primary content. Ordinary vector-space, representation, smooth-map,
and invariant-subspace notions are used in their standard meanings; no
undeclared replacement object is introduced. The newly registered MIT
Lecture 5, Definitions 5.1 and 5.7, pp. 28 and 30, supplies the standard
admissibility and local-finiteness conventions. ABPTV supplies the intended
compact-representation setting. The final entry now lists the module and
its eight public definitions and comparison declarations inspected here.
Gate 5 passes because this review compares their actual conditions and
proofs, including smoothness and derivative independence. Mere link
existence is not treated as evidence of alignment. Compiler certification
remains separate.

## Full Harish-Chandra-module condition

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.harish_chandra_modules
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/harish_chandra_modules.md
decision: accepted
definition_decision: accepted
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
  prompt: "Are all Harish-Chandra conditions retained for an actual compact group mapping with finite kernel to an actual real Lie group?"
  verdict: "Yes. Smooth local finiteness, smooth compact-type multiplicities, actual differential compatibility, covariance for every element of the full complexified Lie algebra, and finite generation for the specified enveloping action are all present. Finite kernel permits the genuine compact covering groups used by ABPTV."
```

**Actual groups and finite kernel.** The current definition uses actual
finite-dimensional real Lie groups G and K, with K compact and both
groups Hausdorff. The given group homomorphism is required to be smooth
and have finite kernel. These hypotheses occur in the definition; they
are not consequences inferred from arbitrary algebraic actions. This
scope includes ordinary compact subgroup inclusions and compact finite
covering groups mapping into the linear ambient group. In particular,
the ABPTV compact covering group need not map injectively to the linear
group: its distinguished two-element covering kernel is permitted.

This is the Harish-Chandra-pair convention for a compact group with a
finite-kernel map into the ambient group. The finite-kernel condition
mathematically gives an injective infinitesimal inclusion, while actual
differentiation is still used in the definition. Proving a general
formal theorem that this differential is an injective Lie homomorphism
is a separate comparison obligation; the predicate does not supply an
unrelated abstract infinitesimal map.

**Actual complexified Lie action.** The ambient real Lie algebra is
Mathlib's actual `GroupLieAlgebra IG G`, defined on its tangent space at
the identity with the invariant-vector-field bracket. The complex Lie
algebra is its existing scalar extension `ℂ ⊗[ℝ] GroupLieAlgebra IG G`.
The specified action is a complex Lie algebra homomorphism into the
existing complex-linear endomorphisms of the same vector space V.

**Differential compatibility without vacuity.** The compact infinitesimal
map is the actual derivative `mfderiv IK IG i 1`. For every smooth
finite-dimensional subrepresentation, the definition compares the actual
finite-subspace orbit derivative, followed by its existing inclusion in
V, with the action of `1 ⊗ₜ di(X)`. It quantifies every vector in every
such subrepresentation and every vector of the actual compact tangent
Lie algebra. The smooth-local-finiteness conjunct ensures that every
vector of V belongs to at least one such subspace. Thus this differential
condition cannot be satisfied vacuously merely by omitting smooth finite
subspaces. The derivative comparison reviewed above removes dependence
on the auxiliary norm used in any one such subspace.

**Full covariance.** The covariance condition quantifies every compact
element, every vector of V, and every element of the full complexified
ambient Lie algebra. The real adjoint map used there is the actual
derivative of actual conjugation by the image of the compact element.
`TensorProduct.map` with identity on the complex scalar factor is its
standard complexification. The condition is therefore the stated
covariance for all complex infinitesimal operators, including when K is
disconnected. It is not restricted to a selected real basis or to the
compact Lie algebra.

**Exact enveloping action.** `IsFinitelyGeneratedLieAction` first takes
`UniversalEnvelopingAlgebra.lift ℂ σ`, the existing algebra homomorphism
extending the specified Lie action. `Module.compHom` restricts the
existing endomorphism action on V along this very homomorphism. By its
definition, an enveloping-algebra element acts by evaluation of the
corresponding endomorphism on the original vector. The condition is then
exactly `Module.Finite` for this action. There is no unrelated module
action or a finite-generation assertion over the wrong coefficient ring.
The theorem `envelopingAction_ι_apply` invokes the universal property's
generator identity and proves that the canonical generator associated
to X acts as the specified endomorphism σ(X). The two concluding
projection theorems extract precisely smooth local finiteness and
admissibility from the complete predicate.

**Definition and source scope.** The finite-kernel formulation retains
every condition in the written definition, including admissibility and
enveloping-algebra finite generation. MIT Lecture 5, Definition 5.7,
supports the usual Harish-Chandra-module conditions in the connected
compact-group convention. The present entry states explicitly the
finite-cover setting and full covariance needed in the ABPTV context;
it does not attribute a globalization theorem or a construction of
these real groups to that definition. The final entry now lists all
seven public declarations in the actual module. Their correspondence,
including the real-action comparison below, was examined independently
here, so Gate 5 passes. This does not certify compilation or axioms.

**Underlying real action and Hermitian forms.** The final definition
`realLieAction` composes the complex Lie homomorphism restricted to real
scalars with the canonical real-linear inclusion X mapping to 1 tensor X.
Its preservation of brackets follows in the actual proof from the
tensor-product bracket formula and the original Lie-homomorphism law.
`realLieAction_apply` states the literal evaluation identity. The resulting
map has exactly the real Lie-homomorphism type required by the existing
`IsInvariantHermitianForm` and `IsUnitarizable` predicates. This comparison
does not require skew-adjointness for every complex infinitesimal generator
and does not assert existence of an invariant positive form. The new
dependency on `unitary_shimura.invariant_hermitian_forms` is a genuine
dependency of the final comparison paragraph.

## Remaining obligations and review boundaries

These definitions concern supplied actual Lie groups and supplied
actions. They do not construct the split algebraic group, a Lie-group
structure on its real points, a Cartan involution, its compact fixed
group, or the actual nonlinear covering group. Applying them to the
specific groups in ABPTV still requires those constructions and the
identification of the chosen compact finite-kernel map. Genuineness
remains the separate existing covering-group predicate.

The general theorems asserting that differentials of smooth group
homomorphisms preserve Lie brackets and that the finite-kernel compact
map has injective differential remain comparison theorems. The
definition uses their actual differential maps, rather than replacing
them by unverified abstract Lie algebra homomorphisms. No unitary
globalization, principal-series construction, or existence of an
invariant positive definite form follows solely from this definition.

The parent agent must separately verify final elaborated signatures,
compilation, and axioms before assigning completion metadata. At the
time of this review the source predicates are mathematically complete
in the stated finite-kernel Harish-Chandra-pair scope. No node status,
verification metadata, or Lean source was changed by this reviewer.

The earlier algebraic-foundations review was amended only to record the
three newly added central-isogeny Lean links; its Gate 5 now passes on
the previously established independent source correspondence. No new
compiler certification was added to that amendment. The reviewer stops
after this report.
