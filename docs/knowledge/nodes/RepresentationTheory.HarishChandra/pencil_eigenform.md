---
id: harish_chandra.pencil_eigenform
title: Joint eigenforms for a linear combination
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.common_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PencilEigenform
  declarations:
  - Langlands.HarishChandra.Jacquet.pencil_eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Joint eigenforms for a linear combination

**Lemma.** Suppose $`A,B`$ commute and preserve a finite codimensional subspace $`U\subset V`$. If $`\chi`$ is a weight of $`(A+tB)^t`$ on $`U^\perp`$, there exists a simultaneous eigenform for $`A,B`$ in $`U^\perp`$ with weights $`\mu,\eta`$ such that $`\chi=\mu+t\eta`$.

**Proof.** Apply the common eigenform lemma to the commuting family $`rA+sB`$, preserving the prescribed eigenvalue at $`(1,t)`$. Read the two weights at $`(1,0)`$ and $`(0,1)`$ and use linearity on a nonzero simultaneous eigenform. $`\square`$
