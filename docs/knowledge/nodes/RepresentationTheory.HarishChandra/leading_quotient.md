---
id: harish_chandra.leading_quotient
title: Factorization of the lowest ordinary eigenforms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_estimate
- harish_chandra.jacquet_tests
- harish_chandra.jacquet_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeadingQuotient
  declarations:
  - Langlands.HarishChandra.Jacquet.IsLeadingQuotient
  - Langlands.HarishChandra.Jacquet.IsLeadingQuotient.map
  - Langlands.HarishChandra.Jacquet.ExcludesRay.leading
  - Langlands.HarishChandra.Jacquet.leading_of_tests
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Factorization of the lowest ordinary eigenforms

**Definition.** Let $`A`$ be an operator on $`D`$, let $`ND`$ be the sum of images of operators in $`N`$, and let $`U\subset D`$ be a subspace. The quotient $`D/U`$ carries the ordinary eigenforms on the lower ray from $`\chi`$ if every $`f\in D^*`$ killing $`ND`$ and satisfying $`fA=(\chi-t)f`$ for some real $`t\ge0`$ kills $`U`$.

**Proposition.** This property is preserved by an intertwining map $`T:D\to D'`$ whenever $`U'\subset T(U)`$, with the same indexing of the generators. It holds if each functional of nilradical torsion has on $`U`$ a polynomial annihilator nonzero on that ray. In particular the ordinary polynomial bound on $`U`$ suffices.

**Proof.** For the first assertion pull the eigenform back along $`T`$. For the second, an ordinary form has torsion order at most one, so the specified polynomial gives $`0=f(p(A)v)=p(\chi-t)f(v)`$ for $`v\in U`$. The last assertion follows by the same identity with the common polynomial. $`\square`$
