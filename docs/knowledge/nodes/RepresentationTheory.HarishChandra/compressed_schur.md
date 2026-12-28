---
id: harish_chandra.compressed_schur
title: Schur’s lemma on a finite dimensional subspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompressedSchur
  declarations:
  - Langlands.HarishChandra.compressed_schur
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Schur’s lemma on a finite dimensional subspace

**Theorem.** Let $`\pi`$ be a simple complex representation of a monoid
$`D`$ on $`V`$. Let $`j\colon U\to V`$ and $`p\colon V\to U`$ be linear with
$`pj=1`$, where $`U`$ is finite dimensional. If $`T\in\mathrm{End}(U)`$
commutes with $`p\pi(d)j`$ for all $`d\in D`$, then $`T`$ is a scalar.

**Proof.** The assertion is immediate for $`U=0`$. Otherwise choose
an eigenvector $`x\ne0`$ of $`T`$ with eigenvalue $`\lambda`$. The vectors
$`v\in V`$ with $`Tp\pi(d)v=\lambda p\pi(d)v`$ for every $`d\in D`$ form
a subrepresentation. It contains $`jx\ne0`$ by the commutation
hypothesis. Thus it is $`V`$. Taking $`d=1`$ and $`v=jy`$ for arbitrary
$`y\in U`$ gives $`Ty=\lambda y`$. $`\square`$
