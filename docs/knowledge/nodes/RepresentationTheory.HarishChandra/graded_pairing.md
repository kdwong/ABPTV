---
id: harish_chandra.graded_pairing
title: Ordinary exponents from a pairing on locally finite vectors
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.completed_grading
- harish_chandra.completion_exponents
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.GradedPairing
  declarations:
  - Langlands.HarishChandra.Jacquet.GradedPairing
  - Langlands.HarishChandra.Jacquet.GradedPairing.weight
  - Langlands.HarishChandra.Jacquet.GradedPairing.ordinary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary exponents from a pairing on locally finite vectors

**Definition.** A graded pairing of two completions with gradings $`A,B`$ is a bilinear form on their locally finite parts that is nondegenerate on the first factor and satisfies $`L(Ax,y)=L(x,By)`$.

**Proposition.** Suppose both gradings have finitely many positive generating weights and act algebraically on the respective ordinary coinvariants. A graded pairing implies that every lower ray occurring on the first ordinary quotient occurs on the second.

**Proof.** Lift a lowest eigenvector to the first completion. Pairing it with the second locally finite part gives a nonzero eigenform of the same exponent. Local finiteness yields an eigenvector at this exponent. The equivalence for lower rays on the second completion gives the assertion. $`\square`$
