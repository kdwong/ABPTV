---
agent: statement-definition-proof-alignment-verifier
targets:
  - node_id: unitary_shimura.normalized_root_homomorphisms
    path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/normalized_root_homomorphisms.md
  - node_id: unitary_shimura.root_element_spectral_lemmas
    path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/root_element_spectral_lemmas.md
decision: accepted
created_at: "2026-11-01"
summary: "The normalized rank-one definition uses the actual tangent Lie algebra and actual compact differential; the eight spectral results hold for arbitrary complex representations under exactly their stated hypotheses."
inputs:
  - docs/knowledge/mdblueprint.yml
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/normalized_root_homomorphisms.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/root_element_spectral_lemmas.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/root_rotation_structure.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/01_introduction/notation.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/00_prerequisites/01_lie_groups/lie_group_differential.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/01_introduction/central_double_cover_definition.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedRootHomomorphisms.lean
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RootElementSpectral.lean
  - lean/.lake/packages/realcoveringgroup/RealCoveringGroup/Representations/Genuine.lean
  - lean/.lake/packages/mathlib/Mathlib/Algebra/Lie/Weights/Basic.lean
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
  notes: "Each verdict applies to both targets. Source spans are not required by project configuration, but ABPTV (4.3) and Remark 4.10 were checked directly. Complete definitions and proofs were read in addition to the bounded declaration bundles."
generality:
  reviewed: true
  prompt: "Does normalization retain actual maps without a whole-ambient Killing hypothesis, and do the spectral results avoid unnecessary finiteness, irreducibility, or centrality assumptions?"
  verdict: "Yes. The generic normalization uses a Cartan subalgebra and a smooth automorphism with smooth inverse; its split-Cartan and Cartan-involution specialization is explicit. The spectral results concern arbitrary complex representations and require the prescribed square identities only where used."
alignment_reviews:
  - node_id: unitary_shimura.normalized_root_homomorphisms
    classification: aligned
    declarations_reviewed: 16
  - node_id: unitary_shimura.root_element_spectral_lemmas
    classification: aligned
    declarations_reviewed: 8
proof_verification:
  decision: accepted
  gaps: []
admission: not_performed
---

The two constituents were reviewed independently of their authors. The
mathematical source is [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3),
equation (4.3), printed p. 710, and Remark 4.10, printed p. 712. The supplied
paper was checked directly. Equation (4.3) places the diagonal line in the
split Cartan subalgebra, the upper root line in the corresponding root space,
and the compact line in the compact Lie algebra, with compatibility between
negative transpose and the Cartan involution. Remark 4.10 gives the spectral
consequences of the prescribed square identities. It also emphasizes that the
prescribed lift is important. Neither constituent replaces that lift by an
arbitrary preimage.

The first constituent uses the existing trace-zero matrix Lie algebra
$`\mathfrak{sl}_2(\mathbb R)`$. Its matrices $`H,E,F`$ have exactly the displayed
entries, and its compact generator is $`J=E-F`$. Negative transpose preserves
trace zero and satisfies

$$
[-X^{\mathsf T},-Y^{\mathsf T}]=-[X,Y]^{\mathsf T}.
$$

Thus the constructed map is a Lie automorphism. Its inverse is the same map.
The checked matrix relations are $`[H,E]=2E`$, $`[H,F]=-2F`$, and $`[E,F]=H`$;
negative transpose sends $`H,E,F`$ respectively to $`-H,-F,-E`$, and fixes $`J`$.
These identities establish precisely the accompanying matrix statements.

The defining predicate `IsNormalizedRootHom` is the conjunction of smoothness
of the given homomorphism $`i:C\to G`$, nonvanishing of $`\varphi`$, the condition
$`\varphi(H)\in\mathfrak a`$, the condition that $`\varphi(E)`$ belongs to the
ordinary simultaneous $`\alpha`$-eigenspace, membership of $`\varphi(J)`$ in the
range of the actual derivative $`di_1`$, and the identity
$`\varphi\circ\tau=d\theta\circ\varphi`$. The eigenspace is the existing
`LieModule.weightSpace`, whose defining condition is
$`[A,v]=\alpha(A)v`$ for every $`A\in\mathfrak a`$; it is not a generalized
eigenspace. The root index is the existing `a.root`. No new root carrier,
independently chosen differential, or independently chosen compact inclusion
appears.

The ambient Lie algebra is the actual `GroupLieAlgebra IG G`. The compact
range is the range of `mfderiv IC IG i 1`, and the automorphism of the ambient
Lie algebra is the previously established actual `mulAutDifferential`. The
predicate is consequently applicable to the actual compact map of a central
cover, including a map with finite kernel. It does not impose an injective
compact map. It also imposes no whole-ambient nondegeneracy condition on the
Killing form.

The final node explicitly states the generic scope: $`\mathfrak a`$ is a Cartan
subalgebra, and $`\theta`$ and $`\theta^{-1}`$ are smooth. In the ABPTV application
these specialize to the specified split Cartan and Cartan involution. This
clarification agrees with the hypotheses of the defining predicate; no group
involutivity or splitting conclusion is silently inferred from that predicate.
Since $`\tau(J)=J`$, the compatibility identity immediately proves
$`d\theta(Z_\alpha)=Z_\alpha`$. Membership in the actual compact differential
range is the defining range condition itself.

The additional nonvanishing assertion is also proved. If
$`\varphi(E-F)=0`$, then $`\varphi(E)=\varphi(F)`$ and hence
$`\varphi(H)=\varphi([E,F])=0`$. Applying $`\varphi`$ to $`[H,E]=2E`$ gives
$`2\varphi(E)=0`$, so $`\varphi(E)=\varphi(F)=0`$. Every trace-zero real
$`2\times2`$ matrix is a real linear combination of $`H,E,F`$, whence
$`\varphi=0`$, a contradiction. This argument applies to an arbitrary real
target Lie algebra and requires neither finite dimensionality nor a Killing
form on that target.

The second constituent uses the existing algebraic eigenvalue predicate for
complex endomorphisms. Its first six results do not require a covering group.
If $`T^2=1`$, then

$$
T(Tv-v)=-(Tv-v).
$$

Exclusion of the eigenvalue $`-1`$ therefore forces $`Tv=v`$ for every $`v`$. The
converse follows because a nonzero vector cannot satisfy $`v=-v`$ over
$`\mathbb C`$. This establishes the identity-operator criterion without a
dimension hypothesis. If $`T^2=-1`$ and $`Tv=\gamma v`$ for $`v\ne0`$, then
$`\gamma^2=-1`$, hence $`\gamma=i`$ or $`\gamma=-i`$. In particular $`-1`$ is
excluded. These are statements about eigenvalues; no claim that an arbitrary
operator has an eigenvalue is made.

For a group representation, applying $`\rho(m^{-1})`$ to
$`\rho(m)v=-v`$ shows that $`\rho(m^{-1})v=-v`$. Applying the same argument to
$`m^{-1}`$ proves equality of the two $`-1`$ eigenspaces. The inverse-invariance
statement is thus valid on an arbitrary complex vector space.

The final two results use Ma's existing `AlgebraicDoubleCover`, its original
distinguished element, and its existing `IsGenuine` predicate. If
$`m^2=\epsilon`$, then genuineness gives
$`\rho(m)^2=\rho(\epsilon)=-1`$ on the same vector space. The preceding
operator results yield exactly the claimed conclusions. No duplicate cover,
representation, or genuine predicate is introduced. No irreducibility,
centrality of $`m`$, nonzero-space hypothesis, or finite-dimensionality
hypothesis is needed. In particular, the statements remain valid on the zero
space, where the eigenvalue assertions are vacuous.

Both nodes contain precise mathematical definitions or statements as their
principal content. Their logical dependencies are genuine: the first uses
the actual Lie-group differential and the established group and root
conventions; the second uses the specified central cover and genuine action.
The canonical topic is `RepresentationTheory.RealCoveringGroups` in each
case. The bounded declaration bundles locate the principal definition and
spectral theorem without local placeholders. The complete defining expression
and all twenty-four public declarations were also read, rather than treating
declaration links as semantic evidence.

The deterministic knowledge-base check completed with zero errors and
twenty-one warnings concerning inherited placeholders in unrelated
declarations. The recorded axiom checks for all sixteen normalized-root
declarations and all eight spectral declarations contain only `propext`,
`Classical.choice`, and `Quot.sound`. No placeholder was found in either
reviewed source file. The bounded bundles and check output are recorded in
`tmp/abptv-normalized-root-hom-alignment.txt`,
`tmp/abptv-root-element-spectral-alignment.txt`, and
`tmp/abptv-pseudospherical-rank-one-spectral-kb-check.log` outside the
repository.

The results are accepted for the stated scope. Existence of normalized
homomorphisms, their canonical-coroot comparison, uniqueness up to sign,
integration, the prescribed root-element periods, and metaplecticity remain
separate mathematical obligations. They are explicitly retained in the
staged root-rotation theorem. In particular, the square identities are
hypotheses of the general spectral lemmas, not definitions of metaplecticity.
No admission, node status, or verification metadata was changed by this
review.
