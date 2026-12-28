---
id: harish_chandra.common_eigenform
title: Extending an ordinary weight to a joint weight
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform
  declarations:
  - Langlands.HarishChandra.Jacquet.common_vector
  - Langlands.HarishChandra.Jacquet.common_eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Extending an ordinary weight to a joint weight

**Lemma.** A commuting family of endomorphisms preserves a common eigenline in every nonzero finite-dimensional invariant subspace over $`\mathbb C`$. In particular, let $`A_y`$ be commuting operators on a complex vector space $`V`$ preserving $`U`$, and suppose that $`V/U`$ is finite-dimensional. Every eigenvalue of $`A_x`$ on the dual of $`V/U`$ occurs on a simultaneous eigenform for all the $`A_y`$.

**Proof.** Choose a nonzero invariant subspace of smallest dimension. The eigenspace of each operator for any of its eigenvalues on this subspace is nonzero and invariant under the other operators. It equals the chosen subspace. Apply this argument to the prescribed eigenspace in the annihilator of $`U`$. $`\square`$
