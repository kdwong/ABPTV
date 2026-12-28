---
id: harish_chandra.opposite_exponents
title: The comparison of opposite ordinary exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_separation
- harish_chandra.jacquet_eigenforms
- harish_chandra.jacquet_estimate
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OppositeExponents
  declarations:
  - Langlands.HarishChandra.Jacquet.OppositeExponents
  - Langlands.HarishChandra.Jacquet.no_quotient_exponent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The comparison of opposite ordinary exponents

Let $`C`$ range over the submodules of $`V`$. Compare exponents
of $`-a`$ on $`C/\bar{\mathfrak n} C`$ and of $`a`$ on
$`C^\vee/\mathfrak n C^\vee`$, using the quotient of the finite
dual by the annihilator of $`C`$. The comparison at $`\chi`$
means that occurrence of $`\chi`$ in the former implies
occurrence of $`\chi-t`$ for some $`t\ge0`$ in the latter.
Here occurrence is detected by an eigenform on the ordinary
quotient.

Suppose $`q:D\to E`$ maps a subspace $`U`$ onto $`E`$, and for some
polynomial $`p`$ nonvanishing on $`\chi-\mathbb R_{\ge0}`$ we have
$`p(a)\ker q\subseteq\mathfrak n D`$. Then no eigenform of
$`a`$ on $`D`$ of weight $`\chi-t`$ for $`t\ge0`$ which kills
$`U+\mathfrak nD`$ can be nonzero.

**Proof.** For any $`f`$ subtract $`u\in U`$ with the same
$`q`$-image. Applied to $`p(a)(f-u)`$ the given eigenform yields
$`p(\chi-t)`$ times its value on $`f`$. The former expression
vanishes and $`p(\chi-t)\ne0`$. $`\square`$
