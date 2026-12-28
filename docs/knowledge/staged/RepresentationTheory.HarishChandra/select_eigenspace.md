---
id: harish_chandra.select_eigenspace
title: A prescribed eigenspace of a spanning family
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.three_signs
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SelectEigenspace
  declarations:
  - Langlands.HarishChandra.Parabolic.select_eigenspace
---

# A prescribed eigenspace of a spanning family

**Lemma.** Let $`D`$ be a complex endomorphism of $`V`$. Suppose
$`V`$ is spanned by vectors $`v`$ for which there is a $`z\in\mathbb C`$
with $`Dv=zv`$ and $`P(v,z)`$, where $`P`$ is any predicate.
For $`\lambda\in\mathbb C`$, the eigenspace $`\ker(D-\lambda)`$ is
contained in every subspace containing all such vectors with
$`z=\lambda`$.

**Proof.** Write $`U`$ for the sum of the other eigenspaces and
$`W`$ for the span of the indicated vectors of eigenvalue $`\lambda`$.
Then $`U+W=V`$ by the spanning hypothesis. As $`W`$ lies in the
$`\lambda`$-eigenspace and $`U`$ has zero intersection with it,
that eigenspace equals $`W`$. $`\square`$
