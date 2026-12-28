---
id: harish_chandra.polynomial_sections
title: Endomorphisms preserving sections with coefficients in a function algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialSections
  declarations:
  - Langlands.HarishChandra.PreservesSections
  - Langlands.HarishChandra.PreservesSections.const
  - Langlands.HarishChandra.PreservesSections.coefficients
  - Langlands.HarishChandra.PreservesSections.add
  - Langlands.HarishChandra.PreservesSections.smul
  - Langlands.HarishChandra.PreservesSections.mul
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Endomorphisms preserving sections with coefficients in a function algebra

**Definition.** Given a complex subalgebra $`R\subseteq\mathbb C^\Omega`$, let a section be a function $`v:\Omega\to V`$ with $`f\circ v\in R`$ for all $`f\in V^*`$. A family $`A:\Omega\to\mathrm{End}(V)`$ preserves these sections when $`z\mapsto A(z)v(z)`$ is a section whenever $`v`$ is.

**Lemma.** The families preserving sections contain the constant families and are closed under addition, scalar multiplication and composition. Their matrix coefficients belong to $`R`$.

**Proof.** A constant operator acts by composition on the testing forms. Addition and scalar multiplication use the vector space structure of $`R`$, and composition follows by applying the property twice. Constant vector functions are sections and give the coefficient assertion. $`\square`$
