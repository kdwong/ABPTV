---
agent: independent-statement-and-proof-verifier
target:
  node_id: unitary_shimura.cartan_decomposition
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/cartan_decomposition.md
decision: accepted
created_at: "2026-11-01"
inputs:
  - docs/knowledge/mdblueprint.yml
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/cartan_decomposition.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/00_prerequisites/01_lie_groups/cartan_involutions.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CartanDecomposition.lean
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CartanInvolution.lean
summary: "The eigenspace decomposition, bracket relations, finite-dimensional Killing orthogonality, and Cartan signs are mathematically correct and collectively match the thirteen linked declarations."
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
  notes: "The source-span requirement is disabled in mdblueprint.yml. Alignment is assessed from the actual statements and proofs, not from the existence of links."
generality:
  reviewed: true
  prompt: "Which assertions require involutivity, finite dimension, semisimplicity, or Cartan positivity?"
  verdict: "The decomposition is valid for every involutive real Lie automorphism; the bracket inclusions hold for the indicated eigenvectors without further hypotheses. Orthogonality uses the ordinary finite-dimensional Killing form and does not require semisimplicity. The signs use the specified finite-dimensional semisimple Cartan-involution predicate. The real specialization is deliberate for ABPTV; the decomposition also extends to fields of characteristic different from two."
proof_verification:
  decision: accepted
  gaps: []
alignment:
  classification: aligned
  scope: "The linked family of thirteen declarations, considered collectively."
  representative_bundle: "tools.knowledge.lean_alignment --node-id unitary_shimura.cartan_decomposition --declaration Langlands.RealCoveringGroups.existsUnique_eigenspace_add"
admission: not_performed
---

The mathematical statement and the proof were reviewed independently of the
author. The final statement restricts the Killing-form assertion to finite
dimension. This restriction gives the ordinary trace definition of the Killing
form, without invoking Mathlib's extension of trace by zero when a finite basis
does not exist.

The existing eigenspaces at \(1\) and \(-1\) are exactly the two kernels in the
written definition. The declaration `fixedLieSubalgebra` equips the first
eigenspace with the inherited Lie bracket; the second remains a vector
subspace. No closure assertion about the second eigenspace has been added.

The two half-sum formulas lie in their respective eigenspaces by involutivity.
Their sum is the original vector. A vector in their intersection satisfies
\(X=-X\), and multiplication by \(2\) is injective over \(\mathbb R\).
Consequently the eigenspaces are complementary. The existing theorem
`Submodule.existsUnique_add_of_isCompl_prod` then gives exactly the asserted
unique decomposition. These arguments are represented by
`half_add_mem_eigenspace`, `half_sub_mem_eigenspace`,
`half_add_add_half_sub`, `involution_eigenspaces_isCompl`, and
`existsUnique_eigenspace_add`.

Preservation of the bracket by the given Lie automorphism proves the three
bracket relations with eigenvalue products \(1\), \(-1\), and \(1\).
The three declarations `lie_mem_fixed_fixed`, `lie_mem_fixed_antifixed`, and
`lie_mem_antifixed_antifixed` retain precisely those membership assumptions.
Preservation of the Killing form under this same automorphism proves
`killingForm_fixed_antifixed`; its final signature explicitly assumes
`FiniteDimensional ℝ L`.

The predicate `IsCartanInvolution` is the previously defined involutivity and
positive definiteness of the literal form
\(-\kappa(X,\vartheta Y)\). Its restriction to a nonzero fixed vector is
\(-\kappa(X,X)>0\), while its restriction to a nonzero anti-fixed vector is
\(\kappa(X,X)>0\). The two sign declarations contain the required
finite-dimensional semisimple hypotheses and the nonzero-vector assumptions.
The written proof and the formal arguments have the same signs and argument
order.

The five semantic gates pass, with the source gate waived by the project
configuration. The declared dependency supplies the Cartan-involution
predicate; the eigenspaces and the direct-sum assertion are defined in the
node itself. The node makes no assertion about existence of involutions,
global decompositions of Lie groups, compactness, or identification of the
fixed Lie algebra with the Lie algebra of a fixed subgroup.

The deterministic knowledge-base check completed with zero errors and
twenty-one warnings concerning existing placeholders in unrelated algebraic
group and torus declarations. This report does not certify those unrelated
declarations. Compilation and axiom checks for the final Cartan source are
recorded separately by the parent agent. No node status or verification
metadata was changed in this review.
