---
agent: independent-statement-definition-proof-alignment-verifier
targets:
  - node_id: unitary_shimura.rank_one_cover_factorization
    path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/rank_one_cover_factorization.md
  - node_id: unitary_shimura.rank_one_cover_endpoint
    path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/rank_one_cover_endpoint.md
  - node_id: unitary_shimura.metaplectic_roots
    path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/metaplectic_roots.md
decision: accepted
created_at: "2026-11-01"
summary: "The factorization criteria retain actual local inverses and original kernel elements; the endpoint theorems identify the original prescribed curve and derive the alternative base comparison from actual derivatives. The metaplectic predicate is literal smooth nonfactorization on the existing matrix SL2 group."
inputs:
  - docs/knowledge/mdblueprint.yml
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/rank_one_cover_factorization.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/rank_one_cover_endpoint.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/metaplectic_roots.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/one_parameter_subgroups.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/01_introduction/central_double_cover_definition.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_normalization/normalized_root_homomorphisms.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/01_normalization/normalized_root_rotations.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RankOneCoverFactorization.lean
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RankOneCoverEndpoint.lean
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
  notes: "All five verdicts apply to all three targets. Source spans are waived by project configuration, but Definition 4.4 and equations (4.3)-(4.8) were checked. The final endpoint body explicitly includes the endpoint-membership hypothesis and separates the smooth-descent hypotheses from the generic square alternatives."
generality:
  reviewed: true
  prompt: "Are factorization and endpoint comparison stated on the original groups, with actual topology and derivatives, without presupposing the geometric conclusions of the full root-rotation theorem?"
  verdict: "Yes. Algebraic factorization uses only the given central double cover; continuous and smooth descent use their explicit additional hypotheses. The differential endpoint comparison requires smooth one-parameter properties only of the actual projected curves. The metaplectic predicate uses the existing matrix SL2 carrier. Rank-one integration, construction of that carrier's compatible Lie structure, endpoint membership, and source periods are not inferred."
alignment_reviews:
  - node_id: unitary_shimura.rank_one_cover_factorization
    classification: aligned
    declarations_reviewed: 11
  - node_id: unitary_shimura.rank_one_cover_endpoint
    classification: aligned
    declarations_reviewed: 4
  - node_id: unitary_shimura.metaplectic_roots
    classification: aligned
    declarations_reviewed: 1
proof_verification:
  decision: accepted
  gaps: []
admission: not_performed
---

This review concerns the two cover constituents written by another author.
It does not constitute an independent review of the proof of the
one-parameter-subgroup theorem used as a dependency. The mathematical source
is [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Definition 4.4 and
equations (4.3)–(4.8), printed pp. 710–711. Those source passages retain the
actual integrated rank-one homomorphisms, the distinguished covering-kernel
element, and the prescribed rotation endpoint. The reviewed constituents
preserve those distinctions.

For algebraic descent, the source is Ma's existing central double cover
$`q:U\to S`$. Its kernel consists of $`1`$ and the original distinguished element
$`z_q`$. A homomorphism $`F:U\to E`$ kills that kernel precisely when
$`F(z_q)=1`$. The existing surjective-homomorphism descent construction then
gives a homomorphism $`\Psi:S\to E`$ with $`\Psi\circ q=F`$. Conversely, every
such factorization sends $`z_q`$ to the identity. The proof uses the original
projection and its existing kernel description; it introduces neither a new
quotient group nor a replacement cover.

If $`q`$ is an actual covering map, its surjectivity makes it a quotient map.
The equality $`\Psi\circ q=F`$ and continuity of $`F`$ therefore prove continuity
of the same algebraic factor. No smoothness conclusion is drawn from this
topological argument.

Smooth descent is proved separately. A surjective local diffeomorphism has,
at every preimage $`u`$ of $`s`$, an actual local inverse that is smooth near
$`s`$. The composite $`F\circ q^{-1}_{\mathrm{loc}}`$ is consequently smooth
there. The local right-inverse identity identifies this composite with the
algebraic factor $`\Psi`$ on a neighbourhood. Thus $`\Psi`$ is smooth at every
point of $`S`$. The checked argument uses
`localInverse_contMDiffAt` and `localInverse_eventuallyEq_right`, followed by
equality on a neighbourhood. It assumes `IsLocalDiffeomorph` explicitly. In
particular, it does not infer a smooth local inverse merely from the present
smooth-cover predicate.

The commuting diagram $`p\circ F=f\circ q`$ sends $`F(z_q)`$ into the actual
kernel of the target cover $`p:E\to G`$. Hence
$`F(z_q)\in\lbrace1,\epsilon\rbrace`$, with the original distinguished element
$`\epsilon\ne1`$. Under the smooth-descent hypotheses, negating the proved
factorization criterion gives

$$
\text{failure of smooth factorization}
\quad\Longleftrightarrow\quad F(z_q)\ne1
\quad\Longleftrightarrow\quad F(z_q)=\epsilon.
$$

For a supplied actual source element $`r`$ satisfying $`r^2=z_q`$, the homomorphism
identity gives $`F(r)^2=F(z_q)`$. These are transport statements. Neither the
existence of $`r`$ nor its stated source-square identity is proved or silently
assumed to follow from an arbitrary lift.

The metaplectic predicate uses the existing carrier
`Matrix.SpecialLinearGroup (Fin 2) ℝ`, with its existing topology and the
specified compatible charts. Its defining expression is exactly the absence
of a smooth group homomorphism from this actual linear group through which
the given lifted homomorphism factors. The generic predicate on a rank-one
map is used in the node's fixed normalized rank-one context. It is not a
definition by order or by the image of a kernel element. The four following
criteria are consequences of the preceding descent and kernel-image results.
The node explicitly retains construction of the compatible manifold
structures, the actual integrated maps, and their standard matrix
differential comparison as separate obligations. The definition asserts no
existence of those objects.

For endpoint comparison, both lifted curves take values in the original
total group. The given curve in $`p^{-1}(K)`$ is included by its existing
subgroup inclusion; the second curve is the actual composite $`F\circ\eta`$.
The commuting diagram and the base-curve identity give the same projection.
Their values at zero agree because both curves are based at the identity
and $`F`$ is a group homomorphism. Uniqueness of covering lifts on connected
$`\mathbb R`$ therefore proves equality of the curves for every parameter.
The endpoint equality follows by evaluation at $`\pi`$.

The final node introduces $`M\subseteq G`$ and explicitly requires
$`\gamma(\pi)\in p^{-1}(M)`$ for assertions concerning the prescribed
`rootCoverElement`. This is exactly the membership argument in the
declaration; it is not derived by the endpoint comparison. The prescribed
element retains its original underlying curve value in $`E`$. Applying the
homomorphism identity to the supplied source period proves its square
formula. The diagram alone gives the alternatives $`1`$ or $`\epsilon`$; their
smooth factoring or nonfactoring interpretation invokes the explicitly
stated smooth-descent hypotheses. These distinctions correct the possible
ambiguity of the earlier endpoint prose and agree with the checked source.

The alternative endpoint theorem does not assume the global base-curve
identity. Its hypotheses state that the actual projected curves are smooth
one-parameter subgroups of the given Hausdorff boundaryless real Lie group
and that their actual manifold derivatives at zero agree. Their initial
values are the identity. The established one-parameter uniqueness theorem
then identifies the projected curves. The preceding covering-lift argument
identifies the original lifted curves. Only continuity is required of the
lift curves themselves in this result. No independently supplied
infinitesimal operator or abstract replacement action appears.

Each node has precise mathematical content as its principal content. Its
dependencies supply the actual cover and prescribed-rotation conventions,
the nonfactorization definition, or the one-parameter uniqueness result
actually used. All three targets have the canonical home topic
`RepresentationTheory.RealCoveringGroups`. The three bounded declaration
bundles resolve the smooth-descent theorem, the actual-derivative comparison,
and the literal metaplectic predicate without local placeholders. Their
complete signatures, defining expressions, and proof bodies were also read;
declaration links alone were not regarded as alignment evidence.

The deterministic knowledge-base check completed with zero errors and
twenty-one warnings concerning inherited placeholders in unrelated
declarations. Its record is
`tmp/abptv-rank-one-cover-review-kb-check.log` outside the repository. The
bounded records are `tmp/abptv-rank-one-factorization-alignment.txt`,
`tmp/abptv-rank-one-endpoint-alignment.txt`, and
`tmp/abptv-metaplectic-definition-alignment.txt`. The recorded checks of all
sixteen public declarations use only subsets of `propext`,
`Classical.choice`, and `Quot.sound`. The final imported check, after the
one-parameter dependency was rebuilt with uniquely named local instances,
passed with exit code zero and is recorded in
`tmp/abptv-rank-one-cover-final-axioms.log`. The endpoint module's final
focused rebuild also completed without diagnostics.

The results are accepted for their stated scope. They do not complete the
full root-rotation structure theorem. Construction and integration of the
rank-one maps, their actual differential comparison, the geometric
endpoint-membership statement, and the source periods remain separate
obligations. No node admission, status, or verification metadata was changed
by this review.
