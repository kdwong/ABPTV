---
id: harish_chandra.generic_span
title: Generic spanning in a polynomial family
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.rational_linear_system
- harish_chandra.spectral_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericSpan
  declarations:
  - Langlands.HarishChandra.finite_exceptional_kernel
  - Langlands.HarishChandra.generic_span
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic spanning in a polynomial family

Let $`V`$ be a finite dimensional complex vector space. Let
$`A_i(z)`$, for $`i`$ in an arbitrary set, be polynomial families
of vectors in $`V`$.

**Lemma.** If the vectors span $`V`$ at one point, they span $`V`$
outside a finite subset of the line. Dually, if a family of forms
has zero common kernel at one point, the same holds outside a
finite set.

**Proof.** For the second assertion choose at each exceptional
parameter a nonzero solution of the homogeneous system, and take
zero elsewhere. By elimination with pivots nonzero at the given
point, each coordinate of the chosen solution is annihilated by a
polynomial nonzero at that point. There are only finitely many
zeros for these finitely many polynomials. Apply this assertion
to evaluation on $`A_i(z)`$ in the dual of $`V`$ to obtain the first
assertion. $`\square`$
