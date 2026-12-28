---
id: harish_chandra.bounded_polynomial
title: Bounds on the roots of the ordinary annihilator
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_polynomial
- harish_chandra.bounded_exponents
- harish_chandra.iwasawa_grading
- harish_chandra.finite_coinvariants
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundedPolynomial
  declarations:
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents.annihilator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Bounds on the roots of the ordinary annihilator

**Proposition.** Let $`X`$ be a Harish-Chandra module
with uniform ordinary exponent bounds $`b,c`$ and integral
Iwasawa grading $`H`$. There exists a nonzero polynomial $`p`$
annihilating $`X/\mathfrak u X`$ such that every root $`z`$
satisfies $`b\le\mathrm{Re}z\le c`$.

**Proof.** Osborne's lemma implies finite dimensionality
of the quotient. The grading preserves $`\mathfrak u X`$.
Apply the minimal annihilator lemma and use the bounds on
ordinary eigenforms with the submodule $`X`$ itself. $`\square`$
