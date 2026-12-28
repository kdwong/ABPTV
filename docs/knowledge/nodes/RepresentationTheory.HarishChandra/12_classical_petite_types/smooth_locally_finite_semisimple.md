---
id: unitary_shimura.smooth_locally_finite_semisimple
title: Semisimplicity of smooth locally finite compact representations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteCompactIntertwinerLifting
  declarations:
  - Langlands.RealCoveringGroups.isSemisimpleRepresentation_of_smoothLocallyFinite
verification:
  alignment: pending
---

# Semisimplicity of smooth locally finite compact representations

**Proposition.** Let $`K`$ be a compact Hausdorff topological group with a smooth real manifold structure. Suppose that every vector of a complex representation $`V`$ of $`K`$ lies in a finite-dimensional invariant subspace on which the orbit maps are smooth. Then $`V`$ is semisimple.

**Proof.** A finite-dimensional smooth representation of $`K`$ is semisimple by the [[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|equivariant lifting lemma]]. By hypothesis the sum of the finite-dimensional smooth invariant subspaces is all of $`V`$. Thus $`V`$ is the sum of simple submodules for the group algebra $`\mathbb C[K]`$, hence semisimple. $`\square`$
