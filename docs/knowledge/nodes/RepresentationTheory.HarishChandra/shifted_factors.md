---
id: harish_chandra.shifted_factors
title: Possible exponents on a higher ordinary quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.spanning_grading
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ShiftedFactors
  declarations:
  - Langlands.HarishChandra.Jacquet.shifted_factors
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Possible exponents on a higher ordinary quotient

**Lemma.** Let $`B`$ grade the image of a spanning subset of $`\mathfrak u`$ with weights in a finite set $`S`$ of real numbers. Suppose each ordinary exponent of $`B`$ belongs to $`\lbrace a_i+zb_i\rbrace_{i\in I}`$. On every quotient by $`\mathfrak u^d`$ each exponent has the form

$$
  a_i+\sum_{t\in L}t+zb_i
$$

for an index $`i`$ and a finite list $`L`$ in $`S`$.

**Proof.** Let $`f`$ be a nonzero eigenform annihilating $`\mathfrak u^d V`$ of exponent $`\mu`$. The case $`d=0`$ is impossible. If $`f`$ kills $`\mathfrak u V`$ take the empty list. Otherwise $`fY\ne0`$ for some element of the spanning family. For its grading weight $`t`$ one has $`(fY)B=(\mu-t)fY`$, and $`fY`$ kills $`\mathfrak u^{d-1} V`$. Apply induction and insert $`t`$ into the resulting list. $`\square`$
