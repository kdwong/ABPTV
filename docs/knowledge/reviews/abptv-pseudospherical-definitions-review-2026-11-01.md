---
agent: independent-statement-definition-proof-reviewer
created_at: "2026-11-01"
targets:
  - unitary_shimura.normalized_root_rotations
  - unitary_shimura.pseudospherical_types
  - unitary_shimura.metaplectic_roots
  - unitary_shimura.root_rotation_structure
  - unitary_shimura.pseudospherical_weyl_invariance
  - unitary_shimura.pseudospherical_extension
  - unitary_shimura.linear_pseudospherical_types
  - unitary_shimura.pseudospherical_central_character_exceptions
compiler_status: not-verified-by-this-reviewer
---

# Independent review of pseudospherical definitions and retained source goals

The complete current sources of `RootRotations.lean` and
`PseudosphericalTypes.lean`, the final ten-declaration references in each
corresponding entry, the six separated source entries, and ABPTV pp.
710–718 were inspected. The reviewed modules were written by other
authors. This reviewer authored the earlier normalized-root-homomorphism
dependency; the present report does not serve as an independent review
of that earlier module. The actual differential, compact-type quotient,
and spectral-level dependencies were also inspected in the preceding
separate review.

This report accepts conditional definitions and their stated elementary
consequences. It does not certify compilation, axiom inspection, admission,
or the geometric existence and comparison theorems. The deterministic
knowledge check on the revised entries returned zero errors and 22
warnings concerning the working tree and inherited proof placeholders.
Its output is retained outside the repository in
`tmp/abptv-pseudospherical-definitions-review-check.log`. All eight entries
have the canonical home topic `RepresentationTheory.RealCoveringGroups`.

## Normalized compact rotations

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.normalized_root_rotations
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/normalized_root_rotations.md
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
  prompt: "Are the compact tangent vector and root element obtained from the same actual normalized one-parameter subgroup, and is the resulting scope conditional?"
  verdict: "Yes. The definition requires smoothness, the identity initial value, the one-parameter subgroup law, and equality of the actual projected derivative with the given rank-one generator. The compact tangent vector is the actual derivative and the root element is the actual value at pi. Existence, uniqueness, integration, and comparison with a Lie-group exponential are not asserted."
```

The predicate `IsNormalizedRootRotation` uses an actual group homomorphism
$`i:K\to G`$, an actual Lie homomorphism $`\varphi`$, and a curve in the
actual group $`K`$. Its conditions are precisely smoothness,
$`\gamma(0)=1`$, the additive-to-multiplicative group law, and
$`d(i\circ\gamma)_0(1)=\varphi(J)`$. The surrounding normalized-root
hypothesis is supplied separately; the predicate does not assert that an
arbitrary input $`\varphi`$ is normalized. The parent combines these two
conditions explicitly. The general group-map formulation includes the
covering application with $`i`$ equal to the original projection composed
with the actual inverse-image subgroup inclusion.

`rootCompactGenerator` is the actual manifold derivative of this curve
in the real direction $`1`$, transported from the tangent space at
$`\gamma(0)`$ to the tangent space at $`1`$ using the supplied equality.
No independent tangent vector or linear identification is an input.
`rootCoverElement` is the same curve's actual value at $`\pi`$, with an
explicit proof that this value lies in the original inverse-image
subgroup. It does not choose an element of that fiber by surjectivity.

The derivative comparison applies the manifold chain rule to the actual
maps and uses smoothness of $`i`$ explicitly. The reversed-parameter
derivative is the negative derivative by composition with real negation.
The group law gives $`\gamma(-t)=\gamma(t)^{-1}`$, hence reverses the
prescribed endpoint by inversion. No period or order conclusion follows
from these proofs, and none is asserted by this entry.

The entry's formal definition and propositions are its primary content.
Its two declared dependencies supply the normalized matrix generator and
the actual covering subgroups. The cited equations (4.3) and (4.6)–(4.8)
locate the intended ABPTV construction accurately. The text explicitly
describes the one-parameter-subgroup formulation as conditional on
supplied curves and reserves the exponential comparison. Each of its ten
Lean references was compared with the actual source; link existence was
not treated as alignment evidence.

## Pseudospherical, fine, and petite types

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.pseudospherical_types
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/pseudospherical_types.md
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
  prompt: "Does Definition 4.9 retain general reductive scope, actual normalized root data, irreducibility without an added genuineness condition, and containment of an actual compact type?"
  verdict: "Yes, within the explicitly conditional setting. The full ambient Lie algebra is not required to have nondegenerate Killing form. The existing nonzero Cartan weights index actual normalized Lie homomorphisms and compatible compact curves. The spectral predicates retain the source thresholds and use actual differentials. Full-representation containment is expressed by an existing injective intertwiner. The construction of the supplied geometric setting is not claimed."
```

**Actual subgroup and root data.** `IsNormalizedRootFamily` requires
$`K=G^\theta`$ and $`M=(B\cap\theta(B))\cap G^\theta`$, together with
involutivity of the actual smooth group automorphism. Its supplied
Cartan subalgebra is identified by `IsSubgroupLieAlgebra` with the range
of the actual differential of the actual inclusion
$`B\cap\theta(B)\hookrightarrow G`$. This includes smoothness and
injectivity of that inclusion differential. The triangularizability
condition is over the real field on the actual ambient tangent Lie
algebra.

The index is the existing `a.root`. Its construction requires finite
dimension and the Cartan condition, but does not require `IsKilling` on
the whole ambient Lie algebra. Thus the construction does not exclude a
split central torus by imposing a semisimple Killing-form criterion.
For every actual root, the family requires both the normalized Lie
homomorphism, including the true simultaneous eigenspace condition, and
a compact rotation whose actual projected derivative is that same
$`\varphi_\alpha(J)`$. Finally it requires the actual value at $`\pi`$ to
belong to the actual inverse-image subgroup of $`M`$.

The family condition is not a construction of algebraic real points,
a Borel subgroup, a Cartan involution, or a covering Lie structure.
Those remain supplied by the surrounding mathematical setting. In
particular, it does not prove that an arbitrary subgroup supplied as
$`B`$ is Borel. This is consistent with the entry's explicit conditional
scope and its reference to the existing notation entry.

**Prescribed vectors and elements.** `compactRootVectors` uses the
actual derivatives of those same curves, with their identity initial
values. `prescribedRootElements` uses their values at $`\pi`$ and the
membership proofs already required by the family condition. These are
not independently supplied operators, unrelated Lie-algebra elements,
or arbitrary lifts of elements of the linear group. This distinction is
essential in ABPTV Remark 4.10: the other covering-fiber lift can change
the pseudospherical condition on a genuine representation.

**Definition 4.9(1).** `IsPseudosphericalMType` requires
`Representation.IsIrreducible` of the given representation of the
original inverse-image subgroup, and excludes the eigenvalue $`-1`$ at
every prescribed root element. It adds no genuineness requirement. This
matches Definition 4.9, which precedes the genuinely nonlinear
specializations. It also permits the trivial covering group in the
linear case.

**Definition 4.9(2).** The three compact predicates are the previously
proved predicates on the existing compact-type quotient, applied to the
same actual compact root-vector family, with bounds $`1/2`$, $`1`$, and $`2`$.
Their operators are the actual orbit differentials, complexified by the
existing tensor-product construction and evaluated at
$`i\otimes\widetilde Z_\alpha`$. The original smoothness,
irreducibility, and finite-dimensionality of compact representatives
are retained by `CompactType`; the definitions do not replace the
compact-type carrier.

**Definition 4.9(3).** `IsPseudosphericalRepresentation` quantifies an
existing finite-dimensional representation of the original inverse-image
compact subgroup, with explicit smoothness and irreducibility. It
requires its compact type to be pseudospherical and an existing
`Representation.IntertwiningMap` into the restriction of the given
representation along the actual subgroup inclusion. Injectivity states
literal containment of this representative. No irreducibility,
genuineness, or auxiliary action is imposed on the full representation.

**Elementary consequences and links.** The two threshold implications
are exactly monotonicity of the existing level predicate. Independent
sign invariance is supplied by the proved compact-level theorem.
Reversal gives the inverse endpoint by the rotation theorem, and the
root-element spectral theorem proves that exclusion of $`-1`$ is invariant
under this inversion. These prove the entry's elementary proposition;
they do not prove existence or sign uniqueness of normalized root data.
The final ten Lean references agree with these actual definitions and
the two explicit threshold theorems. Their dependencies supply the
remaining elementary consequences. ABPTV Definition 4.9 and Remark 4.10
support the definitions with the exact scope stated above.

## Separated metaplectic definition

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.metaplectic_roots
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/metaplectic_roots.md
decision: accepted
definition_decision: accepted
statement_decision: accepted
proof_decision: not_applicable
lean_source_alignment_decision: not_claimed
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: not_applicable
```

The definition retains failure of factorization of the actual integrated
rank-one homomorphism through the linear $`\mathrm{SL}_2(\mathbb R)`$.
It specifies the connected nontrivial double cover, the commuting maps,
and their normalized differential comparison. It does not replace
nonfactorization by an order condition. The standard smooth
factorization convention is appropriate for the Lie-group maps in
Definition 4.4. The construction of their manifold structures and
integration is expressly absent. This is an accepted mathematical
definition that remains staged without a Lean declaration; this review
does not certify it as formalized.

## Separated theorem statements

The following five statements have accurate ABPTV locators and retain
the restrictions needed by their conclusions. Each has a formal
mathematical statement as its primary content, grounded in the declared
definitions and standard notions used there. No Lean declaration or
alignment certification is supplied for any of them. Their source
discussions do not constitute completed formal proofs.

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.root_rotation_structure
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/root_rotation_structure.md
decision: accepted
statement_decision: accepted
proof_decision: gap
lean_source_alignment_decision: not_claimed
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: not_applicable
```

This entry retains the existence, integration, coroot identification,
sign uniqueness, inverse-image membership, exponential comparison,
metaplectic and nonmetaplectic periods, and the resulting eigenvalue
integrality assertions. The revised final statement explicitly quantifies
the smooth finite-dimensional complex representation $`\mu`$ of the actual
$`\widetilde K`$. These conclusions require the genuine geometric and
period theorems, not merely the supplied-curve predicate. In particular,
the notation $`\exp_{\widetilde G}(\pi Z_\alpha)`$ is an identification to
be proved under the actual covering differential, not a new exponential
function introduced by the conditional definition. The missing formal
proof concerns these stated structure theorems in their full scope.

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.pseudospherical_weyl_invariance
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/06_compact_types/pseudospherical_weyl_invariance.md
decision: accepted
statement_decision: accepted
proof_decision: gap
lean_source_alignment_decision: not_claimed
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: not_applicable
```

The combined statement is deliberately restricted to the nontrivial
connected double cover of the split real form of a simple algebraically
simply connected group. This retains the hypothesis of the root-length
classification, while the centrality and genuine pseudospherical Weyl
invariance assertions remain within that scope. The finite
central-character theorem is available, but the geometric conjugation
and Weyl-representative calculations are not supplied by it. These,
together with the covering classification and period identifications,
remain required formal proofs.

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.pseudospherical_extension
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/pseudospherical_extension.md
decision: accepted
statement_decision: accepted
proof_decision: gap
lean_source_alignment_decision: not_claimed
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: not_applicable
```

The statement of Proposition 5.2 retains its Section 5 group and cover
hypotheses, and applies to irreducible pseudospherical representations
without adding genuineness. The source explicitly treats the nongenuine
case through the linear-group result. The logarithmic eigenvalue
prescription explains uniqueness, but does not itself prove existence.
The entry properly retains the rank-two bracket calculations, the
maximal-torus construction, descent, and the integration of the compact
representation as obligations. Those obligations are substantial, not
consequences of the new definitions.

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.linear_pseudospherical_types
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/06_compact_types/linear_pseudospherical_types.md
decision: accepted
statement_decision: accepted
proof_decision: gap
lean_source_alignment_decision: not_claimed
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: not_applicable
```

The entry distinguishes the connected algebraic group from its possibly
disconnected real points. The revised text defines the complex parameter
space and quantifies every parameter. The normalized principal series
and distinguished constituents now have an explicit defining reference
and dependency. The statements about the component group, identity
components, restrictions of principal series and constituents, and
unitarizability agree with Lemmas 4.19–4.20. They remain unformalized;
their required structure, restriction, and representation-theoretic
proofs have not been obtained from the relative spectral predicates.

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.pseudospherical_central_character_exceptions
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/pseudospherical_central_character_exceptions.md
decision: accepted
statement_decision: accepted
proof_decision: gap
lean_source_alignment_decision: not_claimed
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: not_applicable
```

The revised entry explicitly assumes $`n\geq1`$, the Section 5 simple
algebraically simply connected group, and its connected nontrivial
double cover. This repairs the possible misapplication to a trivial
cover permitted by the parent definition. The two exceptional families
and their common global central characters agree with Lemma 5.1(2).
The required character and case calculations remain a separate proof.

## Final scope of the review

The rotation and pseudospherical entries are accepted as conditional
definitions with the displayed proved elementary consequences. The
metaplectic definition is accepted as a staged mathematical definition,
without a Lean certification. The five separated theorem statements are
accepted with explicit proof gaps and must remain staged. The original
existence, integration, period, classification, extension, disconnected
linear-group, and exceptional-character assertions have therefore not
been silently discarded or certified by the new definitions. No node
verification or status was changed by this reviewer.
