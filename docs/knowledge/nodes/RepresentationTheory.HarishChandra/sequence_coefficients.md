---
id: harish_chandra.sequence_coefficients
title: Scalar coefficients and finite compact multiplicities
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_multiplicity
- harish_chandra.regular_vectors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.SequenceCoefficients
  declarations:
  - Langlands.HarishChandra.Formal.finite_coefficients
  - Langlands.HarishChandra.Formal.coefficient_span
  - Langlands.HarishChandra.Formal.evaluate_sequence
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar coefficients and finite compact multiplicities

Let $`F_n:V\to W`$ be compact equivariant linear maps with rational
source and admissible target for a reductive compact algebraic group.

**Lemma.** For fixed $`v`$ the sequences $`(f(F_n v))_n`$, as $`f`$
varies in $`W^*`$, are contained in a finite dimensional space. If
$`V`$ has countable dimension, all these sequences together lie in
a countably spanned space. For any linear form $`\varphi`$ on sequences
there is a vector $`w`$ with $`f(w)=\varphi((f(F_n v))_n)`$ for all $`f`$.

**Proof.** All $`F_n v`$ belong to a single finite dimensional compact
subspace. Expand in a basis with coefficients $`c_i(n)`$. This gives
the first assertion and the formula $`w=\sum_i\varphi(c_i)w_i`$.
Take the union over a countable spanning set of $`V`$ and use
linearity in $`v`$ for the countability assertion. $`\square`$
