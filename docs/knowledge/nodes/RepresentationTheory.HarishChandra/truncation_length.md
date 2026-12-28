---
id: harish_chandra.truncation_length
title: Finite length from first coinvariants and bounded exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.truncation_order
- harish_chandra.finite_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.TruncationLength
  declarations:
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents.truncation_rank
  - Langlands.HarishChandra.Jacquet.HasBoundedExponents.finite_length
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite length from first coinvariants and bounded exponents

**Theorem.** Suppose an admissible algebraic module $`V`$ has the
uniform ordinary exponent bounds $`[b,c]`$ for an integral Iwasawa
grading with finite-dimensional nilpotent $`\mathfrak u`$.
If $`V/\mathfrak u V`$ is finite dimensional, then $`V`$ has finite
length. In fact for each integer $`d\ge0`$ with $`c<b+d`$ every
strict chain of submodules has at most
$`\dim(V/\mathfrak u^dV)`$ strict inclusions.

**Proof.** All the truncations are finite dimensional by induction
on the order. The image of a submodule in the indicated
truncation has dimension at most the dimension of the truncation.
By the order reflection theorem the dimension increases strictly
on every strict inclusion. This gives the bound and both chain
conditions. $`\square`$
