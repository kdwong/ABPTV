---
id: harish_chandra.vector_polynomial
title: Evaluation and divisibility of vector polynomials
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parameter_line
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.VectorPolynomial
  declarations:
  - Langlands.HarishChandra.Jacquet.eval_ext
  - Langlands.HarishChandra.Jacquet.eval_parameter
  - Langlands.HarishChandra.Jacquet.eval_affineLift
  - Langlands.HarishChandra.Jacquet.eval_onto
  - Langlands.HarishChandra.Jacquet.parameter_injective
  - Langlands.HarishChandra.Jacquet.eval_kernel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation and divisibility of vector polynomials

**Lemma.** Vector polynomials over $`\mathbb C`$ are determined by their evaluations. Multiplication by $`z`$ is injective, and evaluation at $`a`$ sends $`Tf`$ to $`a f(a)`$. Evaluation is onto with kernel $`(T-a)V[z]`$. For an affine family $`A(z)`$, the action $`\widetilde A`$ satisfies $`(\widetilde A f)(a)=A(a)f(a)`$.

**Proof.** Apply every linear form to the coefficients. A scalar polynomial vanishing at infinitely many points is zero. This gives both uniqueness and injectivity of multiplication by $`z`$. Evaluation on constants is onto. For a monomial $`z^n v`$, subtract its value $`a^n v`$ and use the divisibility of $`z^n-a^n`$ by $`z-a`$. Additivity gives the assertion on the kernel. The two evaluation formulas follow by linearity. $`\square`$
