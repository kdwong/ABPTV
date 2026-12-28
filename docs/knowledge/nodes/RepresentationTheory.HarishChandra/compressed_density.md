---
id: harish_chandra.compressed_density
title: All endomorphisms on a finite dimensional summand
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.admissible_commutant
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompressedDensity
  declarations:
  - Langlands.HarishChandra.compressed_density
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# All endomorphisms on a finite dimensional summand

Suppose $`\pi`$ is a simple monoid representation on $`V`$ containing
the operators of a rational admissible action of a reductive group.
Its commutant is scalar by the preceding lemma. Let $`j:U\to V`$, $`p:V\to U`$ be linear with
$`pj=1`$, and $`U`$ finite dimensional.

**Lemma.** For every endomorphism $`T`$ of $`U`$ there is an element $`r`$
of the complex monoid algebra such that $`p\pi(r)j=T`$.

**Proof.** The endomorphism $`jTp`$ commutes with the commutant.
Apply the Jacobson density theorem to the images under $`j`$ of a
finite spanning set of $`U`$. The element of the algebra obtained
in this way agrees with $`jTp`$ on $`j(U)`$, as required. $`\square`$
