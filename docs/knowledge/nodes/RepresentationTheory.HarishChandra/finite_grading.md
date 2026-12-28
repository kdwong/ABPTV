---
id: harish_chandra.finite_grading
title: The locally finite part of a grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteGrading
  declarations:
  - Langlands.HarishChandra.Jacquet.finiteFor
  - Langlands.HarishChandra.Jacquet.finiteGrading
  - Langlands.HarishChandra.Jacquet.polynomial_finiteGrading
  - Langlands.HarishChandra.Jacquet.eigenvector_finiteFor
  - Langlands.HarishChandra.Jacquet.eigenvector_of_eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The locally finite part of a grading

**Definition.** The locally finite part of $`A`$ consists of all $`v`$ killed by a nonzero polynomial in $`A`$. It is an $`A`$-stable subspace, since products of annihilators work for sums and $`A`$ commutes with its polynomials.

**Lemma.** Every eigenform exponent of a locally finite operator occurs on an eigenvector.

**Proof.** If $`fA=\chi f`$, choose $`v`$ with $`f(v)\ne0`$. The least-degree annihilator $`p`$ of $`v`$ vanishes at $`\chi`$ by applying $`f`$. Then $`(p/(X-\chi))(A)v`$ is a nonzero eigenvector by minimality. $`\square`$
