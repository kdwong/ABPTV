---
id: harish_chandra.cartan_forms
title: Extremal Cartan forms in an invariant subspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_tests
- harish_chandra.extreme_eigenvector
- harish_chandra.common_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanForms
  declarations:
  - Langlands.HarishChandra.Jacquet.cartan_form
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Extremal Cartan forms in an invariant subspace

**Lemma.** Let $`V`$ be a module for a complex semisimple Lie algebra with Cartan $`\mathfrak t`$ and positive root algebra $`\mathfrak n^+`$ defined by the real part of a regular grading $`\Delta`$. Suppose $`W\subset V^*`$ is nonzero, finite dimensional and invariant under the transposes of $`\mathfrak t`$ and $`\mathfrak n^+`$. There exists a nonzero Cartan eigenform in $`W`$ annihilating $`\mathfrak n^+V`$.

**Proof.** Choose an eigenvector of the transpose of $`\Delta`$ having eigenvalue of least real part on $`W`$. A positive root operator applied on the right lowers the real part strictly, so this vector vanishes on $`\mathfrak n^+V`$. Its annihilator condition defines a nonzero subspace of $`W`$ stable under all Cartan operators, since the Cartan normalizes $`\mathfrak n^+`$. The commuting transposes have a common eigenvector on this subspace. $`\square`$
