---
agent: alignment-verifier
node_id: affine_group_schemes.real_points_topology
repository: langlands
declaration: Langlands.AlgebraicGeometry.realPointsTopology
classification: aligned
created_at: "2026-10-31T17:17:45+00:00"
---

# Lean Alignment Review: affine_group_schemes.real_points_topology

```yaml
agent: alignment-verifier
node_id: affine_group_schemes.real_points_topology
repository: langlands
declaration: Langlands.AlgebraicGeometry.realPointsTopology
classification: aligned
evidence:
- markdown: Use the existing real-point group Hom_R(Spec R,G), and evaluate global
    regular functions by pullback followed by the canonical identification of global
    sections on Spec R with R.
  lean: "points \u211D G \u211D; realPointsEvaluation G p f := (Scheme.\u0393SpecIso\
    \ (.of \u211D)).hom (p.left.appTop f)."
  note: The original point carrier and the actual usual real field are retained. The
    direction of the global-section isomorphism is correct.
- markdown: The topology is induced by evaluation into the product of real fields
    indexed by global regular functions.
  lean: realPointsTopology := TopologicalSpace.induced (realPointsEvaluation G) inferInstance;
    continuous_realPointsEvaluation and continuous_realPoints_iff.
  note: This is precisely the initial topology and its universal property, not an
    image of the Zariski topology. The topology instance is local.
- markdown: For affine G, global functions separate real points and the induced space
    is Hausdorff.
  lean: "realPointsEvaluation_injective [IsAffine G] uses ext_of_isAffine and \u0393\
    SpecIso injectivity; realPoints_t2Space follows from the induced embedding."
  note: Affineness is required for separation and the joint-multiplication theorem,
    but not for the generic topology definition or continuity criterion.
- markdown: Any morphism over R between group schemes induces a continuous map; a
    group-preserving morphism induces a continuous group homomorphism. Inversion is
    continuous.
  lean: realPointsEvaluation_postcomp and continuous_realPoints_postcomp use arbitrary
    Over-morphisms; realPointsMap and continuous_realPointsMap additionally require
    IsMonHom; continuous_realPoints_inv uses generic postcomposition with GrpObj.inv.
  note: Covariance in the point map and contravariance in pullback agree. Inversion
    is not incorrectly assumed to be a group homomorphism.
- markdown: For affine G, multiplication is jointly continuous and the real points
    form a Hausdorff topological group.
  lean: continuous_realPoints_mul [IsAffine G] uses tensor induction on coordinate
    comultiplication and the existing Hopf-spectrum equivalence; realPoints_isTopologicalGroup
    combines multiplication and inversion.
  note: The Hopf coordinate presentation is a proved comparison. It does not replace
    the original group or topology and requires no finite generation.
risks:
- This review does not certify compilation or axiom dependence; those are the parent
  agent's separate checks.
- Finite-coordinate comparison and a compatible manifold/Lie-group structure remain
  separate. On nonaffine schemes the regular-function topology need not be the usual
  analytic topology.
recommendation: Accept source alignment of the topology definition and its fifteen
  linked declarations, including affine joint multiplication continuity and the topological-group
  result; do not infer the outstanding analytic comparisons.
```
