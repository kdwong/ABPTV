---
id: harish_chandra.torsion_decomposition
title: Decomposition of the full-dual torsion into generalized weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.TorsionDecomposition
  declarations:
  - Langlands.HarishChandra.Jacquet.torsion_decomposition
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Decomposition of the full-dual torsion into generalized weights

**Proposition.** Let $`\mathcal N`$ have finite-dimensional span and suppose $`E/\mathcal N E`$ is finite-dimensional. If $`A`$ normalizes the linear span of $`\mathcal N`$, the nilradical torsion in $`E^*`$ is spanned by its nonzero generalized eigenvectors for $`-A^t`$.

**Proof.** The annihilator of $`\mathcal N^k E`$ is stable under $`-A^t`$ and finite-dimensional by the preceding proposition. Decompose this annihilator into generalized eigenspaces. Each element of the torsion belongs to one of these annihilators. $`\square`$
