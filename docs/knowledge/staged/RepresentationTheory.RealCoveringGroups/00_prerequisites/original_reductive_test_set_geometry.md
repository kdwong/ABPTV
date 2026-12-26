---
id: unitary_shimura.original_reductive_test_set_geometry
title: Geometry of the literal original reductive test set
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_reductive_level_comparison
  - unitary_shimura.reductive_level_coroot_set
  - unitary_shimura.original_derived_ideal_inclusions
  - unitary_shimura.connected_adjoint_ideals
  - unitary_shimura.highest_weight_tested_roots
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalConnectedTestSetInvariance
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalReductiveTestSetGeometry
  declarations:
    - Langlands.RealCoveringGroups.lieAdjoint_mem_reductiveLevelCorootSet_of_normalizes
    - Langlands.RealCoveringGroups.exists_fixed_real_cartan_of_mem_reductiveLevelCorootSet
verification: {}
---

# Geometry of the literal original reductive test set

Retain the original reductive group, connected compact source, normalized
split root family and prescribed fundamental Cartan of the complete
original reductive comparison. Let \(D\) be the literal global tested
coroot set.

**Theorem.** Every \(T\in D\) belongs to
\(\mathfrak b_{\mathbb C}\) and is \(iZ\) for some
\(Z\in\mathfrak b\cap\mathfrak k\). Every original connected compact
element normalizing \(\mathfrak b\) preserves \(D\).

**Proof.** The intrinsic component coroot belongs to its prescribed
component Cartan. Both original inclusions place its image in
\(\mathfrak b_{\mathbb C}\). By the complete comparison,
\(T=\pm\operatorname{Ad}(p(k))(iZ_\alpha)\). The normalized generator
\(Z_\alpha\) is real and fixed by the involution, and the original
compact adjoint action commutes with that involution. Thus \(T=iZ\)
for a fixed real \(Z\). Its imaginary part belongs to \(\mathfrak b\),
proving the first assertion.

The original connected compact action preserves every original ambient
ideal. Its restriction to an original derived component therefore induces
an actual automorphism of that component. If the original element normalizes
\(\mathfrak b\), this restriction normalizes the prescribed component
Cartan and commutes with the restricted involution. Literal component
coroot-set invariance applies. The same original inclusions then show that
the whole union is preserved. \(\square\)
