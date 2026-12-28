---
id: harish_chandra.countable_sections
title: Countable spanning sets of regular sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
- harish_chandra.regular_vectors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableSections
  declarations:
  - Langlands.HarishChandra.countable_coordinates
  - Langlands.HarishChandra.countable_sections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Countable spanning sets of regular sections

**Lemma.** For a complex affine algebraic group $`K`$, its coordinate algebra is countably spanned over $`\mathbb C`$. If $`E`$ is countably spanned, so is the space of all regular maps $`K\to E`$ taking values in finite-dimensional subspaces.

**Proof.** Monomials in a finite set of algebra generators span $`\mathbb C[K]`$. Products of these monomials and a countable spanning set of $`E`$ form a countable family. To express any given section, take coordinates in a finite-dimensional subspace containing its image, extend the coordinate forms linearly to $`E`$, and expand the resulting regular functions and basis vectors in the two spanning sets. $`\square`$
