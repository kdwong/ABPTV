---
id: harish_chandra.truncated_tests
title: Annihilating polynomials at a fixed finite order
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_tests
- harish_chandra.jacquet_torsion
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.TruncatedTests
  declarations:
  - Langlands.HarishChandra.Jacquet.test_polynomial
  - Langlands.HarishChandra.Jacquet.truncated_polynomials
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Annihilating polynomials at a fixed finite order

**Lemma.** Let $`U\subseteq D`$ be invariant under $`A`$ and let $`W\subseteq D`$ have finite codimension. Suppose every linear form $`f`$ vanishing on $`W`$ has a polynomial $`p_f`$ nonzero on $`\chi-\mathbb R_{\ge 0}`$ with $`f(p_f(A)U)=0`$. Then there is a polynomial $`p`$ nonzero on this ray with $`p(A)U\subseteq W`$. Consequently, if the individual hypothesis holds for the entire torsion dual and all $`D/N^jD`$ are finite dimensional, then there are polynomials $`b_j`$ with $`b_j(\chi)=1`$ and $`b_j(A)U\subseteq N^jD`$.

**Proof.** Multiply the polynomials for a finite spanning set in $`W^\perp`$. Each factor preserves $`U`$ and the factors commute. The resulting polynomial maps $`U`$ into the common kernel of the functionals, which is $`W`$. Apply this to $`W=N^jD`$ and divide the polynomial by its value at $`\chi`$. $`\square`$
