---
id: harish_chandra.jacquet_ordinary
title: The ordinary exponent condition for a split parabolic
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.levi_coinvariants
- harish_chandra.jacquet_roots
- harish_chandra.jacquet_bruhat
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetOrdinary
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.excludesRay
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ordinary exponent condition for a split parabolic

**Proposition.** Let $`P,\bar P`$ be opposite splittings with common
Levi and grading element $`a`$, and let $`D`$ be a pair module. Suppose
$`D/\mathfrak nD`$ is Harish-Chandra for the Levi and separated for
the powers of a family $`M\subset\mathfrak l`$. Let $`U\subset D`$
be stable under $`a`$. Suppose the functionals annihilated by some
power of $`\mathfrak n+M`$ have a finite filtration with first space
vanishing on $`U`$ and remaining quotients spanned by generalized
weights $`\mu`$ of the negative transpose of $`a`$ satisfying
$`\mathrm{Re}\mu<-\mathrm{Re}\chi`$. Then there is a
polynomial nonzero on $`\chi-\mathbb R_{\ge0}`$ carrying $`U`$ into
$`\mathfrak nD`$ when evaluated at $`a`$.

**Proof.** The action of $`a`$ has a nonzero annihilator on the Levi
coinvariants. Replace the nilradical by its positive homogeneous
generators, which give the same powers. The Levi normalizes them,
so the assertion follows from
[[node:harish_chandra.jacquet_bruhat|the filtration criterion]].
$`\square`$
