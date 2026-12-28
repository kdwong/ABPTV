---
id: harish_chandra.lowest_polynomials
title: Annihilators of the positive layers above a lowest exponent
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_bounds
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LowestPolynomials
  declarations:
  - Langlands.HarishChandra.Jacquet.lowest_polynomials
  - Langlands.HarishChandra.Jacquet.lowest_normalized
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Annihilators of the positive layers above a lowest exponent

**Lemma.** Let $`[A,Y]=c_Y Y`$ for the generators of $`\mathfrak n`$, with $`c_Y`$ ranging over a finite set $`S`$ of positive real numbers. Suppose $`p`$ annihilates $`V/\mathfrak nV`$ and has no root on $`\chi-\mathbb R_{>0}`$. For each $`k`$ there is a polynomial $`b_k`$ equal to one at $`\chi`$ and annihilating $`\mathfrak nV/\mathfrak n^k V`$ for $`k\ge1`$.

**Proof.** Start with $`b_0=1`$. If $`b_k`$ sends $`\mathfrak nV`$ into $`\mathfrak n^k V`$ and has no root on the closed lower ray, then $`b_k p`$ sends $`V`$ into $`\mathfrak n^kV`$. Take the product of $`(b_k p)(X-c)`$ over $`c\in S`$. Moving the factor for $`c_Y`$ past $`Y`$ gives the desired containment. Each factor is nonzero on the closed ray by strict positivity. Divide by the value at $`\chi`$. $`\square`$
