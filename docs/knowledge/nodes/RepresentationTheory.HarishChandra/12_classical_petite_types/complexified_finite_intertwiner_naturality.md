---
id: unitary_shimura.complexified_finite_intertwiner_naturality
title: Intertwiners of complexified differentials of finite representations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSubrepresentationDifferential
  declarations:
  - Langlands.RealCoveringGroups.complexifiedFiniteRepresentationDifferential_natural_of_intertwining
verification:
  alignment: pending
---

# Intertwiners of complexified differentials of finite representations

**Proposition.** A complex-linear intertwiner between two smooth
finite-dimensional representations of the same real Lie group
intertwines the complexifications of their differentials.

**Proof.** The assertion on a real tangent follows by differentiating
the identity of the two orbit maps. On a simple tensor it follows
by complex linearity of the intertwiner. Additivity extends the
identity to every complexified tangent. $`\square`$
