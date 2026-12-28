---
id: harish_chandra.external_tensor_actions
title: External tensor products and contractions
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.CoinducedPiProductLieAction
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExteriorPowerContraction
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExteriorTensorIntertwining
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalPiTensorDecomposition
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductIrreducibility
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductJointAction
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductDistinguishedSubquotient
  declarations:
  - Langlands.RealCoveringGroups.pointwisePiCoinducedMap
  - Langlands.RealCoveringGroups.exteriorPowerFirstFactor
  - Langlands.RealCoveringGroups.exteriorPowerContraction
  - Langlands.RealCoveringGroups.tensorIntertwiningMapComp
  - Langlands.RealCoveringGroups.splitFactorProductGroupEquiv
  - Langlands.RealCoveringGroups.externalPiTensorProduct_splitFactorEquiv
  - Langlands.RealCoveringGroups.externalPiTensorProduct
  - Langlands.RealCoveringGroups.externalPiTensorProductMap
  - Langlands.RealCoveringGroups.piTensorFactorAlgHom
  - Langlands.RealCoveringGroups.piTensorProductDifferential
  - Langlands.RealCoveringGroups.IsSimpleJointTypeSubquotient
---

# External tensor products and contractions

For a finite family of group representations, the product group acts on a pure tensor by acting on each factor separately. The corresponding Lie algebra action is the sum of the actions in the individual factors.

The following entries give the precise hypotheses and applications.

- [[node:unitary_shimura.tensor_product_irreducibility|Irreducibility of External Tensor Products]]
- [[node:unitary_shimura.type_c_mixed_exterior_tensor|The inflated two-row classes in the compact symplectic group]]
