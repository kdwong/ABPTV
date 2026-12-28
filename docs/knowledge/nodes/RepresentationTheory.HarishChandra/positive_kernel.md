---
id: harish_chandra.positive_kernel
title: Finite polynomial kernels for an arbitrary positive grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_completed_kernel
- harish_chandra.jacquet_positive
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PositiveKernel
  declarations:
  - Langlands.HarishChandra.Jacquet.positive_kernel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite polynomial kernels for an arbitrary positive grading

**Lemma.** Let $`N`$ be a set of positive weight vectors for a grading $`a`$ of a finite dimensional Lie algebra acting on $`V`$. If $`V/NV`$ is finite dimensional, the kernel of each nonzero polynomial in the completed action of $`a`$ is finite dimensional.

**Proof.** The space spanned by the represented root operators is contained in the image of the Lie algebra. Their positive weights may be taken from a finite list with strictly positive minimum, by the spectrum of the adjoint action. Apply the finite kernel theorem. $`\square`$
