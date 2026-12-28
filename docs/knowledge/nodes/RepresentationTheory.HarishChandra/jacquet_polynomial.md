---
id: harish_chandra.jacquet_polynomial
title: Polynomials in a grading operator
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial
  declarations:
  - Langlands.HarishChandra.Jacquet.polynomial_mem
  - Langlands.HarishChandra.Jacquet.polynomial_intertwine
  - Langlands.HarishChandra.Jacquet.polynomial_weight
  - Langlands.HarishChandra.Jacquet.polynomial_shift
  - Langlands.HarishChandra.Jacquet.polynomial_residue
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomials in a grading operator

**Lemma.** Let $`A`$ and $`B`$ be endomorphisms of complex vector spaces and let $`p\in\mathbb C[X]`$.
For every $`A`$-stable subspace $`U`$, $`p(A)U\subset U`$. If $`TA=BT`$ then $`Tp(A)=p(B)T`$. In particular $`qA=\chi q`$ implies $`qp(A)=p(\chi)q`$, and $`AY-YA=cY`$ implies $`p(A-c)Y=Yp(A)`$. If $`(A-\chi)v\in U`$ then $`p(A)v-p(\chi)v\in U`$.

**Proof.** The first two assertions follow by addition and composition from the assertions for constants and $`X`$. Taking $`B=\chi`$ gives the scalar formula, and taking $`T=Y`$ and $`B=A-c`$ gives the translation formula. For the last assertion use the divisibility of $`p(X)-p(\chi)`$ by $`X-\chi`$ and $`A`$-stability. $`\square`$
