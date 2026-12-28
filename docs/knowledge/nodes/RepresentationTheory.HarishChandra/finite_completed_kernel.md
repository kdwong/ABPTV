---
id: harish_chandra.finite_completed_kernel
title: Finite dimensionality of the kernel of a grading polynomial
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_layers
- harish_chandra.component_polynomial
- harish_chandra.finite_quotient_spectrum
- harish_chandra.finite_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCompletedKernel
  declarations:
  - Langlands.HarishChandra.Jacquet.finite_completed_kernel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite dimensionality of the kernel of a grading polynomial

**Theorem.** Let the operators in $`N`$ have finite dimensional span, with positive weights in a finite set for the grading $`A`$. If $`V/NV`$ is finite dimensional then the kernel of every nonzero polynomial in the completed grading is finite dimensional.

**Proof.** Apply the layer bound to an annihilator of $`V/NV`$ and the given polynomial $`d`$. Beyond a fixed layer $`m`$, the layer annihilators are coprime to $`d`$. For a vector annihilated by $`d`$, vanishing at level $`m`$ implies vanishing at every higher level by the component lemma. It implies vanishing at the lower levels by compatibility. Thus projection to $`V/N^mV`$ is injective on the kernel. The quotient is finite dimensional by finite dimensionality of its dual annihilator. $`\square`$
