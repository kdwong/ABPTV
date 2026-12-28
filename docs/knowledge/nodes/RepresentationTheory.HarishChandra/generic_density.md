---
id: harish_chandra.generic_density
title: Persistence of density on finite dimensional subspaces
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compressed_density
- harish_chandra.generic_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericDensity
  declarations:
  - Langlands.HarishChandra.polynomial_endomorphism
  - Langlands.HarishChandra.generic_density
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Persistence of density on finite dimensional subspaces

Let $`\pi_z`$ be a family of complex monoid representations on
$`V`$ with polynomial scalar coefficients. Suppose $`\pi_{z_0}`$ is
simple and its operators include a rational admissible action of
a reductive group $`K`$. Let $`p:V\to U`$, $`j:U\to V`$ satisfy $`pj=1`$
and let $`U`$ be finite dimensional.

**Proposition.** For all but finitely many $`z`$, the linear span of
$`p\pi_z(d)j`$, for $`d`$ in the monoid, is $`\mathrm{End}(U)`$.

**Proof.** For a basis $`u_i`$ of $`U`$ and its dual $`u_i^*`$,
$`A=\sum_i u_i^*\otimes A u_i`$ as an endomorphism. Hence every
functional on these endomorphisms is a sum of matrix coefficients.
The required spanning at $`z_0`$ follows from Jacobson density. Apply
generic spanning on the line. $`\square`$
