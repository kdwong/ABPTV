---
agent: independent-statement-definition-proof-reviewer
created_at: "2026-11-01"
targets:
  - unitary_shimura.compact_representation_differential
  - unitary_shimura.compact_type_level
compiler_status: not-verified-by-this-reviewer
---

# Independent review of finite representation differentials and compact-type levels

The complete sources of `FiniteRepresentationDifferential.lean` and
`CompactTypeLevel.lean`, their two staged entries with the final nine and
ten Lean references, and the actual orbit-derivative and compact-type
definitions on which they depend were inspected. Neither reviewed module
was authored by this reviewer. This report applies the mdblueprint
statement, definition, proof, and five-gate reviews. It does not certify
compilation or the results of axiom inspection, and it does not admit nodes.

The deterministic knowledge check returned zero errors and 22 warnings.
The warnings concern the uncommitted working tree and inherited proof
placeholders. The output is retained outside the repository in
`tmp/abptv-compact-differential-level-review-check.log`. The canonical topic
registry, the available mdblueprint topic-model instructions, and both
RealCoveringGroups catalogues were consulted. Both entries have the
canonical home topic `RepresentationTheory.RealCoveringGroups`.

## Actual finite representation differential

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.compact_representation_differential
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/compact_representation_differential.md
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
  prompt: "Is the differential the actual orbit derivative on the given finite representation, with correct scalar linearity and transport, rather than an independently supplied action?"
  verdict: "Yes. The source requires only a smooth finite-dimensional complex representation. The formal construction retains its vector space and scalar actions, proves real linearity in the actual tangent vector and complex linearity in the representation vector, and proves naturality for the existing representation equivalences. No compactness, irreducibility, or Lie-bracket preservation is silently imposed."
```

**Definition and scalar actions.** The value of
`finiteRepresentationDifferential hV ρ hρ X` at a vector is literally
`finiteOrbitDerivative hV ρ v X`. Thus the construction differentiates the
given orbit map at the identity of the given group. Its target is the
existing complex endomorphism space of the original vector space. It does
not introduce a separately prescribed operator or another representation.
The real scalar action on the vector space is required to be compatible
with its complex action by `IsScalarTower ℝ ℂ V`.

The private addition and complex-scalar proofs compare actual orbit
derivatives under the same finite-basis equivalence using
`finiteOrbitDerivative_map`. The differentiated identities are precisely
the addition and complex-linearity identities of the representation.
Complex multiplication on the finite-dimensional coordinate target is a
continuous real-linear map; its derivative is that same multiplication
map. Consequently the output is complex linear in the vector. Real
linearity in the tangent vector follows from the actual manifold
derivative, again through the established comparison. The simultaneous
linearities therefore have the scalar fields asserted in the entry.

The temporary normed targets occur in private proofs. The public
construction does not require a global normed-space structure on the
representation space and does not impose a topology on an
infinite-dimensional ambient module. The existing comparison with an
arbitrary finite-dimensional normed target supplies independence of the
auxiliary finite basis and compatible norm; smoothness is used when that
comparison applies the chain rule.

**Complexification.**
`complexifiedFiniteRepresentationDifferential` is the complex-linear
extension supplied by the tensor-product universal property on the
existing space
$`\mathbb C\otimes_{\mathbb R}\mathrm{Lie}(K)`$.
Its pure-tensor theorem gives exactly
$`z\otimes X\mapsto z\thinspace d\rho(X)`$.
`imaginaryFiniteRepresentationDifferential` is its value at
$`i\otimes X`$, and its evaluation theorem proves
$`(d\rho(iX))v=i\thinspace(d\rho(X))v`$. These are linear maps. The entry and the
module expressly do not assert that they preserve Lie brackets.

**Naturality and signs.** For an existing
`Representation.Equiv ρ σ`, the intertwining identity of the actual group
actions gives equality of their actual orbit maps after the same linear
equivalence. Differentiating gives
$`T(d\rho(X)v)=d\sigma(X)(Tv)`$.
The proof uses the existing equivalence; it does not substitute an
unrelated invertible map. Complex linearity of that equivalence then gives
the imaginary version. Negation of the imaginary differential follows
from real linearity in the tangent vector and multiplication by $`i`$.

**Sources and dependency grounding.** The smoothness and actual
orbit-derivative comparison are supplied by the declared
`unitary_shimura.smooth_locally_finite` dependency. The cited ABPTV
equation (4.3), Definition 4.9, and Remark 4.10, pp. 710–712, are accurate
locators for the rank-one vectors and the differential notation used in
the application. The elementary differential theorem is proved here; the
entry does not attribute this newly isolated theorem verbatim to ABPTV.

**Lean correspondence.** The final entry lists the module and its nine
public declarations: the real differential and its evaluation, the
complexification and its pure-tensor value, the imaginary differential
and its evaluation, the two intertwining identities, and the negation
identity. Each was compared with the written assertion and the complete
proof. Gate 5 passes on that comparison, independently of the existence
of the links. No compiler result is inferred from those links.

## Spectral level on existing compact types

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.compact_type_level
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/compact_type_level.md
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
  prompt: "Is the level condition literal for the specified actual tangent family, and does it descend to the existing compact-type quotient without changing representatives or spectra?"
  verdict: "Yes. The representative condition applies to every smooth finite-dimensional complex representation, with an explicit nonnegative bound and the eigenvalues of its actual imaginary differential. Isomorphism and independent sign invariance are proved before descent to the existing quotient of smooth irreducible finite-dimensional representations. The tangent family is general deliberately; the ABPTV parent supplies the normalized root family."
```

**Definition.** `HasRepresentationLevelAtMost` requires both $`0\leq c`$
and, for every index and every complex eigenvalue of the actual operator
$`d\rho(iZ_\alpha)`$, the bound $`|\gamma|\leq c`$. It uses the existing
`Module.End.HasEigenvalue` predicate and the ordinary complex norm.
There is no replacement by a bound on chosen vectors, weights, traces,
or arbitrary endomorphisms. The nonnegative-bound condition is retained
even if the indexing family is empty. Irreducibility is unnecessary for
this representative-level definition; it is required by the existing
compact-type carrier used below.

**Isomorphism invariance.** The private eigenvalue comparison transports
a nonzero eigenvector along an existing complex-linear equivalence and
uses its inverse for the converse. Injectivity preserves nonzeroness.
The already proved naturality of the imaginary differential supplies
the precise intertwining hypothesis. The resulting equivalence of level
conditions therefore concerns the same group, the same tangent family,
and exactly the same eigenvalues.

**Independent sign invariance.** Replacing $`Z_\alpha`$ by its negative
negates the actual imaginary differential. The existing eigenvalue
identity for a negative endomorphism sends $`\gamma`$ to $`-\gamma`$;
$`|-\gamma|=|\gamma|`$ preserves the bound. The proof permits a different
sign choice at every index and proves both implications. It does not
assert existence or uniqueness up to sign of ABPTV's normalized root
homomorphisms.

**Existing compact-type quotient.** `HasCompactTypeLevelAtMost` descends
the representative predicate through the existing `CompactType`:
isomorphism classes in the existing full subcategory of smooth
irreducible `FDRep` objects. The proof extracts the underlying existing
`FDRep` isomorphism and its actual representation equivalence, and then
uses the proved isomorphism invariance. No second compact-type setoid,
representation carrier, or intertwiner is introduced. The evaluation
theorem on `compactTypeMk` is the precise descended representative
condition. Thus both smoothness and irreducibility required by the
compact-type definition are retained.

**Monotonicity and thresholds.** The representative and quotient
monotonicity proofs use transitivity of the real order, including
nonnegativity of the larger bound. The two final implications are
$`1/2\leq1`$ and $`1\leq2`$ for the same actual tangent family. They do not
establish any converse or any compact extension theorem.

**Sources, dependencies, and Lean correspondence.** The declared
notation dependency supplies the existing compact types, and the
differential dependency supplies their actual operators. The ABPTV
locators include Definition 4.9(2), which gives exactly the absolute-value
bounds $`1/2`$, $`1`$, and $`2`$. The child deliberately states a relative
level for any specified tangent family. Its final sentence restricts the
ABPTV application to the separately normalized root-rotation family;
this child does not identify an arbitrary family with those roots.

The final entry lists the module and all ten public declarations: the
representative predicate, its monotonicity and two invariances, the
existing-quotient predicate and its evaluation, its monotonicity and sign
invariance, and the two threshold implications. Their actual definitions
and proofs agree with the written entry. Gate 5 passes on this direct
comparison, not merely on reference resolution.

## Scope retained

Both reviewed entries are accepted within their explicit scope. Neither
entry proves normalized-root existence, integration, period identities,
metaplectic root classification, the compact extension theorem, nor the
existence of invariant positive Hermitian forms. None of these assertions
is needed for the two statements reviewed here. Their later applications
must supply the actual normalized root family and the relevant group
structures. No node verification or status was changed by this reviewer.
