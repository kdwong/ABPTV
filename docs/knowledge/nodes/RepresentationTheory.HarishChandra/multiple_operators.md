---
id: harish_chandra.multiple_operators
title: Cancellation of a common scalar factor in operator products
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.has_multiple
- harish_chandra.regular_vectors
- harish_chandra.operator_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.MultipleOperators
  declarations:
  - Langlands.HarishChandra.multiple_comp
  - Langlands.HarishChandra.multiple_inverse
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Cancellation of a common scalar factor in operator products

**Proposition.** Let $`A(z),B(z)`$ be compact intertwiners between rational representations of a reductive group, with admissible intermediate representation. If the coefficients of $`A`$ belong to $`M(m)`$ and those of $`B`$ to $`M(n)`$, the coefficients of $`BA`$ belong to $`M(mn)`$. If $`BA=1`$ on the dense parameter set, the source is nonzero, and $`m=p`$, $`n=1`$, then $`p`$ is nonzero at the base point.

**Proof.** For fixed $`v`$ the vectors $`A(z)v`$ belong to a finite sum of isotypic components, which is finite dimensional by admissibility. Expanding in a basis expresses a coefficient of $`BA`$ as a finite sum of products. In the last assertion take a coefficient of the identity with value one, and apply the preceding proposition. $`\square`$
