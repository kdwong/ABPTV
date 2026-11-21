---
id: unitary_shimura.type_a_odd_grassmann_evaluation
title: Determination of odd Grassmannian intertwiners by evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_grassmann_highest_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAOddGrassmannHighestWeight_with_evaluation
verification:
  alignment: pending
---

# Determination of odd Grassmannian intertwiners by evaluation

**Proposition.** Let $W$ be a smooth irreducible special orthogonal type occurring in the real Grassmannian in odd dimension. There is a canonical paired highest-weight vector $v\in W$ such that identity evaluation on $v$ is injective on the space of intertwiners from $W$ to the Grassmannian functions.

**Proof.** The evaluation functional of a nonzero intertwiner is a nonzero invariant functional for the special orthogonal block stabilizer. Apply the paired highest-weight construction to this functional. The last assertion of that construction gives injectivity of evaluation on $v$ among all block-invariant functionals. Frobenius reciprocity, in the form of the identity evaluation map for coinduction, gives the asserted injectivity for the intertwining space. $\square$
