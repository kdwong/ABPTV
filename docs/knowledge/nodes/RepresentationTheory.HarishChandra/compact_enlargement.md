---
id: harish_chandra.compact_enlargement
title: A finite compact submodule containing prescribed images
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactEnlargement
  declarations:
  - Langlands.HarishChandra.Casimir.finite_enlargement
  - Langlands.HarishChandra.Casimir.compact_enlargement
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A finite compact submodule containing prescribed images

**Lemma.** Let $`V`$ be a locally finite $`K`$-module, $`S`$ a stable subspace and $`L\subseteq S`$ a finite-dimensional subspace. Then $`L`$ lies in a finite-dimensional $`K`$-submodule contained in $`S`$.

**Proof.** For each member of a basis of $`L`$ choose a finite-dimensional compact submodule containing that vector. Intersect the sum of these submodules with $`S`$. $`\square`$

**Corollary.** Suppose $`V`$ is an algebraic pair module and $`S`$ is a pair submodule. Given a finite-dimensional $`W\subseteq S`$ and finitely many $`X_i\in\mathfrak g`$, there exists a finite-dimensional compact submodule $`U\subseteq S`$ containing $`W`$ and every $`X_i W`$.

**Proof.** Apply the lemma to $`W+\sum_i X_i W`$. $`\square`$
