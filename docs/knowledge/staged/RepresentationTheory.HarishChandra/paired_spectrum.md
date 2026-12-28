---
id: harish_chandra.paired_spectrum
title: Singular directions for two summands interchanged by a symmetric operator
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.least_eigenvalue
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.PairedSpectrum
  declarations:
  - Langlands.HarishChandra.Casimir.paired_spectrum
---

# Singular directions for two summands interchanged by a symmetric operator

**Lemma.** Let $`U,W`$ be subspaces of a finite dimensional real inner product space $`V`$. Let $`D`$ be self-adjoint with $`DU\subset W`$ and $`DW\subset U`$. There is an orthonormal basis $`(Z_i)`$ of $`U`$ and there are numbers $`s_i\ge0`$ and vectors $`X_i\in W`$ such that

$$
 DZ_i=-s_iX_i,\qquad DX_i=-s_iZ_i,\qquad
 X_i=0\space\text{if }s_i=0 .
$$

The $`X_i`$ for which $`s_i>0`$ are orthonormal. For all $`v\in W`$,

$$
 v-\sum_i\langle X_i,v\rangle X_i\in\ker D .
$$

**Proof.** Diagonalize the self-adjoint restriction of $`D^2`$ to $`U`$. Its eigenvalue at a unit eigenvector $`Z_i`$ is $`\Vert DZ_i\Vert^2`$. Take $`s_i=\Vert DZ_i\Vert`$ and $`X_i=-DZ_i/s_i`$ if $`s_i>0`$, and $`X_i=0`$ otherwise. The equations follow immediately. For distinct indices the equality $`\langle DZ_i,DZ_j\rangle=\langle Z_i,D^2 Z_j\rangle=0`$ proves orthogonality. Finally, expansion in the basis of $`U`$ gives

$$
 Dv=\sum_i\langle DZ_i,v\rangle Z_i
     =\sum_i\langle X_i,v\rangle DX_i .
$$

This proves the last assertion. $`\square`$
