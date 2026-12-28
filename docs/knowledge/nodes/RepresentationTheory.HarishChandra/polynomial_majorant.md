---
id: harish_chandra.polynomial_majorant
title: Simultaneous bounds on finitely many polynomials
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_estimate
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.PolynomialEstimate
  declarations:
  - Langlands.HarishChandra.Jacquet.PolynomialEstimate.mono
  - Langlands.HarishChandra.Jacquet.polynomial_majorant
  - Langlands.HarishChandra.Jacquet.finite_majorant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simultaneous bounds on finitely many polynomials

**Lemma.** Let $`S`$ generate a complex algebra. Every finite set of elements of the algebra satisfies the polynomial estimate with a common degree $`d`$ and a common real constant $`C\ge1`$.

**Proof.** The monomials in $`S`$ span the algebra. A monomial of degree $`r`$ satisfies the estimate with $`d=r`$ and $`C=1`$. For a scalar multiple multiply the constant by the modulus of the scalar. For a sum take the larger degree and add the constants. Finally increase the degrees and constants to common upper bounds. $`\square`$
