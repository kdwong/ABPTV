---
id: harish_chandra.three_signs
title: A direct sum of three spectral subspaces
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns
  declarations:
  - Langlands.HarishChandra.Parabolic.three_signs
---

# A direct sum of three spectral subspaces

**Lemma.** Let $`D`$ be an endomorphism of a complex vector space
$`V`$. Let $`U,W,Z`$ be subspaces whose sum is $`V`$. Suppose that
$`U`$ is contained in the sum of the eigenspaces for eigenvalues
of strictly positive real part, $`W`$ in the sum for eigenvalues
of strictly negative real part, and $`Z`$ in $`\ker D`$. Then
each of the first two inclusions is an equality, and the sum
$`U+W+Z`$ is direct.

**Proof.** The sum of eigenspaces for any set of eigenvalues
is disjoint from the sum for its complement. A vector in the
positive spectral subspace, expressed as $`u+w+z`$, therefore
has $`w+z=0`$. This proves the first equality. The argument for
the negative spectral subspace is identical. The same disjointness
separates the first two summands and their sum from the kernel.
$`\square`$
