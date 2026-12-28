---
id: harish_chandra.triangular_polynomial
title: A common annihilator in degree zero
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.triangular_degrees
- harish_chandra.osborne_degree
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TriangularPolynomial
  declarations:
  - Langlands.HarishChandra.Osborne.polynomial_modulo
  - Langlands.HarishChandra.Osborne.triangular_polynomial
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A common annihilator in degree zero

**Lemma.** Let $`D,T`$ be endomorphisms, $`v\in\ker D`$ and $`[D,T]=0`$. Write $`Z`$ for the sum of nonzero eigenspaces of $`D`$. Suppose that $`\mathbf C[T]v\subset F+Z`$ with $`F`$ finite dimensional. Then some nonzero polynomial $`p`$ satisfies $`p(T)v=0`$.

**Proof.** The map $`p\mapsto p(T)v\bmod Z`$ takes values in the image of $`F`$ in the quotient and therefore has nonzero kernel. Each $`p(T)v`$ lies in the zero eigenspace, which is disjoint from $`Z`$. $`\square`$

**Corollary.** Under the hypotheses of the proposition on triangular degrees, let $`\mathfrak g`$ and $`W`$ be finite dimensional. If $`\sigma(H)`$ commutes with $`D`$ and $`v\in W`$, then $`p(\sigma(H))v=0`$ for some nonzero $`p`$.

**Proof.** The union of the $`F_n`$ is stable under $`\sigma(H)`$ and lies in $`F_N+Z`$. The space $`F_N`$ is finite dimensional. Apply the lemma. $`\square`$
