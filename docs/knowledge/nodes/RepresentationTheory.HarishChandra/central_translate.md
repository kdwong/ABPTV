---
id: harish_chandra.central_translate
title: A central compact projection on a finite family of vectors
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_projection
- harish_chandra.compressed_density
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.CentralTranslate
  declarations:
  - Langlands.HarishChandra.central_translate
  - Langlands.HarishChandra.central_translate_span
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A central compact projection on a finite family of vectors

**Proposition.** Let $`\rho`$ be a semisimple complex representation
of $`K`$ on $`V`$. Let $`P\in\mathrm{End}V`$ commute with every
$`K`$-endomorphism. On any finite-dimensional subspace of $`V`$
there is an element of the group algebra whose action agrees with
$`P`$. Thus on a vector function with finite-dimensional span the
pointwise application of $`P`$ is a finite linear combination of
compact translates.

**Proof.** Regard $`V`$ as a semisimple $`\mathbb C[K]`$-module.
The commutation hypothesis puts $`P`$ in the endomorphism ring of
$`V`$ over $`\mathrm{End}_{\mathbb C[K]}V`$. Apply the Jacobson
density theorem to a finite spanning set of the prescribed
subspace. Expand the resulting element in the group algebra.
$`\square`$
