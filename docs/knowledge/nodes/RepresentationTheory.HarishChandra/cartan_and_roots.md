---
id: harish_chandra.cartan_and_roots
title: Cartan subalgebras, roots and positive systems
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexCartanRootSpaces
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ImaginaryLeviCartan
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootParameters
  declarations:
  - Langlands.RealCoveringGroups.complexifiedLieSubalgebra
  - Langlands.RealCoveringGroups.complexificationLieEquiv
  - Langlands.RealCoveringGroups.imaginaryLeviCenterCartan
  - Langlands.RealCoveringGroups.cartanInImaginaryCentralizer
  - Langlands.RealCoveringGroups.IsSubgroupLieAlgebra
  - Langlands.RealCoveringGroups.subgroupLieAlgebraEquiv
  - Langlands.RealCoveringGroups.rootsInLieSubalgebra
  - Langlands.RealCoveringGroups.IsBorelPositiveSystem
---

# Cartan subalgebras, roots and positive systems

For a real Lie subalgebra the complexification is its image in the complexification of the ambient Lie algebra under extension of scalars. The root and positivity conditions below refer to the specified Cartan subalgebra and the chosen positive system.

The following entries give the precise hypotheses and applications.

- [[node:unitary_shimura.highest_weight_spectral_comparison|Highest-weight inequalities and the spectral bound]]
- [[node:unitary_shimura.imaginary_levi_cartan|The Cartan Decomposition for the Imaginary-Parameter Levi]]
- [[node:unitary_shimura.notation|Split real groups, central covers, and Hermitian modules]]
