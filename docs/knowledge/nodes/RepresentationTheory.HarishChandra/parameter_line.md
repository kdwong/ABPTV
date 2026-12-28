---
id: harish_chandra.parameter_line
title: Multiplication by the parameter on polynomial sections
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_sections
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.ParameterLine
  declarations:
  - Langlands.HarishChandra.Jacquet.parameter
  - Langlands.HarishChandra.Jacquet.affineLift
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Multiplication by the parameter on polynomial sections

**Definition.** Write $`V[z]`$ for the space of polynomials with coefficients in a complex vector space $`V`$. Let $`T`$ denote multiplication by $`z`$. For a family $`A(z)`$ of endomorphisms write $`\widetilde A`$ for the endomorphism of $`V[z]`$ which applies $`A(0)`$ coefficientwise plus $`T`$ times the coefficientwise action of $`A(1)-A(0)`$. When $`A(z)=A(0)+z(A(1)-A(0))`$, the endomorphism $`\widetilde A`$ acts pointwise.
