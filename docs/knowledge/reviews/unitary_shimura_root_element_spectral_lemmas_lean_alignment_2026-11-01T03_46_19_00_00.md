---
agent: alignment-verifier
node_id: unitary_shimura.root_element_spectral_lemmas
repository: langlands
declaration: Langlands.RealCoveringGroups.genuine_not_hasEigenvalue_neg_one
classification: aligned
created_at: "2026-11-01T03:46:19+00:00"
---

# Lean Alignment Review: unitary_shimura.root_element_spectral_lemmas

```yaml
agent: alignment-verifier
node_id: unitary_shimura.root_element_spectral_lemmas
repository: langlands
declaration: Langlands.RealCoveringGroups.genuine_not_hasEigenvalue_neg_one
classification: aligned
evidence:
- markdown: The complete stated definitions and accompanying propositions of unitary_shimura.root_element_spectral_lemmas
  lean: Langlands.RealCoveringGroups.not_hasEigenvalue_neg_one_iff_eq_one; Langlands.RealCoveringGroups.not_hasEigenvalue_neg_one_of_sq_eq_neg_one;
    Langlands.RealCoveringGroups.eigenvalue_eq_I_or_neg_I_of_sq_eq_neg_one; Langlands.RealCoveringGroups.representation_inverse_neg_eigenvector;
    Langlands.RealCoveringGroups.hasEigenvalue_inv_neg_one_iff; Langlands.RealCoveringGroups.representation_not_hasEigenvalue_neg_one_iff_eq_one;
    Langlands.RealCoveringGroups.genuine_not_hasEigenvalue_neg_one; Langlands.RealCoveringGroups.genuine_eigenvalue_eq_I_or_neg_I
  note: The inverse, square-one and genuine square-epsilon conclusions are the stated
    general operator consequences, without adding finiteness, irreducibility or centrality.
    They do not prove the geometric period hypotheses.
risks:
- Acceptance is limited to the stated conditional scope. Geometric existence, integration,
  canonical-coroot comparison, period, root-length, Weyl-invariance, compact-extension
  and disconnected linear-group assertions remain staged unless separately proved.
recommendation: Accept the listed conditional definitions and proved elementary comparisons
  only; retain all separated source theorem goals and the unformalized metaplectic
  definition as staged.
```
