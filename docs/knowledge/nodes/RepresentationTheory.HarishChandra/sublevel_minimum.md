---
id: harish_chandra.sublevel_minimum
title: A least real eigenvalue on a subspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.casimir_sublevel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SublevelMinimum
  declarations:
  - Langlands.HarishChandra.Casimir.mem_sublevel
  - Langlands.HarishChandra.Casimir.least_real
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A least real eigenvalue on a subspace

**Lemma.** Suppose $`V_{\le b}`$ is finite dimensional for each $`b`$. For any vector $`v`$ with $`C_Zv=rv`$ and $`r\in\mathbb R`$, $`r\le b`$, one has $`v\in V_{\le b}`$. If a subset of $`V`$ contains a nonzero eigenvector of real eigenvalue then among all such eigenvectors in the subset there exists one of least real eigenvalue.

**Proof.** The first assertion follows from the defining sum. Take as $`b`$ any one of the eigenvalues in question. Choose one nonzero eigenvector for each eigenvalue at most $`b`$ occurring in the subset. These vectors are linearly independent because their eigenvalues are distinct. They lie in $`V_{\le b}`$, so there are only finitely many. Take the least of the resulting nonempty finite set. $`\square`$
