---
id: harish_chandra.scalar_samples
title: Evaluation of a family of linear forms at reciprocal parameters
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_polynomial
- harish_chandra.finite_quotient_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.ScalarSamples
  declarations:
  - Langlands.HarishChandra.sampleParameter
  - Langlands.HarishChandra.sampleValues
  - Langlands.HarishChandra.sampleSections
  - Langlands.HarishChandra.sampleParameter.apply
  - Langlands.HarishChandra.sampleParameter.injective
  - Langlands.HarishChandra.sampleSections.constant
  - Langlands.HarishChandra.sampleSections.parameter
  - Langlands.HarishChandra.sampleParameter.finite_support
  - Langlands.HarishChandra.sampleValues.countable
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation of a family of linear forms at reciprocal parameters

**Definition.** Let $`D\subset\mathbb C^\times`$ and
$`f_z\in V^*`$ for $`z\in D`$. On $`\mathbb C^D`$ set $`(Tu)(z)=z^{-1}u(z)`$.
Define $`\phi(v)(z)=f_z(v)`$ and $`\Phi(x)(z)=f_z(x(z^{-1}))`$.

**Lemma.** The operator $`T`$ is injective and $`\Phi(tx)=T\Phi(x)`$.
Every vector in a finite-dimensional $`T`$-invariant subspace has
finite support. If $`V`$ is countably spanned, every $`f_z`$ is
nonzero and each $`\phi(v)`$ belongs to some such subspace, then
$`D`$ is countable.

**Proof.** The first two assertions follow by evaluation. On the
given finite-dimensional subspace the characteristic polynomial
of $`T`$ vanishes. At any nonzero coordinate of the vector its
reciprocal parameter is a root, so there are only finitely many
such coordinates. Take the union of these finite supports over
a countable spanning family. Each $`z`$ occurs since $`f_z\ne0`$.
$`\square`$
