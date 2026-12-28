---
id: harish_chandra.relative_joint
title: Simultaneous relative ordinary exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.common_eigenform
- harish_chandra.submodule_lie_generation
- harish_chandra.finite_coinvariants
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeJoint
  declarations:
  - Langlands.HarishChandra.Jacquet.relative_joint
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simultaneous relative ordinary exponents

**Lemma.** Let $`V`$ be finitely generated over the enveloping algebra of a finite-dimensional nilpotent Lie algebra $`\mathfrak u`$ and let $`U`$ be an invariant subspace. Suppose that a commuting family $`A_y`$ preserves $`U`$ and normalizes the image of $`\mathfrak u`$. Each weight of one member of the family on $`(U/\mathfrak u U)^*`$ is the corresponding coordinate of a simultaneous weight on that space.

**Proof.** The enveloping algebra is Noetherian, so $`U`$ is finitely generated. Thus $`U/\mathfrak u U`$ is finite dimensional. Normalization gives the induced commuting family. Take a common eigenvector in the prescribed eigenspace of the transposed action, and extend it linearly to $`V`$. $`\square`$
