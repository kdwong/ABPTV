---
id: harish_chandra.orthogonal_completion
title: Completing the noncompact directions in the kernel
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.paired_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.OrthogonalCompletion
  declarations:
  - Langlands.HarishChandra.Casimir.orthogonal_completion
---

# Completing the noncompact directions in the kernel

**Lemma.** Let $`W`$ be a subspace of a finite dimensional real inner product space $`V`$, let $`D`$ be self-adjoint and let $`H\in W\cap\ker D`$. Write $`h=H/\Vert H\Vert`$ for $`H\ne0`$ and $`h=0`$ otherwise. Let $`(X_i)`$ be a finite family in $`W\cap\mathrm{im}D`$ such that

$$
 D\left(v-\sum_i\langle X_i,v\rangle X_i\right)=0
 \qquad (v\in W).
$$

There is an orthonormal family $`(Y_j)`$ in $`W\cap\ker D`$ orthogonal to $`h`$ such that for all $`v\in W`$,

$$
 \sum_i\langle X_i,v\rangle X_i+
 \sum_j\langle Y_j,v\rangle Y_j+\langle h,v\rangle h=v .
$$

**Proof.** Choose an orthonormal basis of $`W\cap\ker D\cap h^\perp`$. Subtract the first sum and the last term from $`v`$. The resulting vector lies in this subspace since the image of $`D`$ is orthogonal to its kernel, and $`\langle h,h\rangle=1`$ unless $`h=0`$. Its coordinates in the chosen basis are $`\langle Y_j,v\rangle`$, again by orthogonality. This proves the identity. $`\square`$
