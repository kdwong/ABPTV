---
id: harish_chandra.countable_torsion
title: Countable dimension of the torsion dual of the inducing module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_torsion
- harish_chandra.jacquet_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableTorsion
  declarations:
  - Langlands.HarishChandra.Jacquet.countable_torsion
  - Langlands.HarishChandra.Jacquet.countable_filtration
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Countable dimension of the torsion dual of the inducing module

**Lemma.** Suppose $`N`$ spans a finite-dimensional space of
operators and $`E/NE`$ is finite dimensional. Then the torsion
dual $`\bigcup_j(N^j E)^\perp`$ is countably spanned. If a
finite filtration starts at zero and each successive term
is contained in the preceding term plus the images of this
dual under countably many linear maps, its last term is
contained in a countably spanned subspace.

**Proof.** Every $`(N^jE)^\perp`$ is finite dimensional.
Take the union of finite spanning sets over all $`j`$.
At each filtration step adjoin the images of this union
under the indicated countably many maps. $`\square`$
