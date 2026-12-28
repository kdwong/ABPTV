---
id: harish_chandra.jacquet_positive
title: Positive directions in a grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_bounds
- harish_chandra.jacquet_lowering
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPositive
  declarations:
  - Langlands.HarishChandra.Jacquet.positive_weights
  - Langlands.HarishChandra.Jacquet.positive_grading
  - Langlands.HarishChandra.Jacquet.positive_stable
  - Langlands.HarishChandra.Jacquet.positive_lowering
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Positive directions in a grading

**Lemma.** Let $`H`$ belong to a finite-dimensional complex Lie algebra and $`R`$ be a set of eigenvectors of $`\mathrm{ad}H`$ of positive real weights. The weights needed for $`R`$ belong to one finite subset of $`\mathbb R_{>0}`$ and have a common positive lower bound. For a representation $`\sigma`$, the operators $`\sigma(R)`$ obey the same commutation laws for $`\sigma(H)`$. In particular $`\sigma(H)`$ preserves the filtration by powers of $`\sigma(R)`$, and the action of each real weight vector has finite filtration degree.

**Proof.** Use the positive real eigenvalues of the adjoint operator, with $`1`$ adjoined to allow for the zero vector. This is a finite nonempty set. Its minimum is strictly positive. Apply the Lie homomorphism to each bracket identity, and apply [[node:harish_chandra.jacquet_bounds|stability of the grading]] and [[node:harish_chandra.jacquet_lowering|the finite degree bound]]. $`\square`$
