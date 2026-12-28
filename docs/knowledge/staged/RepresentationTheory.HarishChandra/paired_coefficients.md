---
id: harish_chandra.paired_coefficients
title: Coefficients of the noncompact action in the paired directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.paired_directions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.PairedCoefficients
  declarations:
  - Langlands.HarishChandra.Casimir.paired_coefficients
---

# Coefficients of the noncompact action in the paired directions

**Lemma.** Retain the two families of the paired directions lemma, and suppose $`D=0`$ if $`H=0`$. Let $`A_i`$ be skew-adjoint operators on the second summand $`W`$, with $`A_i X_h=-DZ_i/\Vert H\Vert`$ for $`H\ne0`$, and $`A_i X_h=0`$ otherwise. Then $`a_{ijk}=\langle X_k,A_i X_j\rangle`$ are skew in the last two indices,

$$
 A_i X_j=\sum_k a_{ijk}X_k,\qquad a_{ihk}=0\quad (i\ne k).
$$

Moreover there is $`t>0`$ such that for every $`i`$, either $`2ta_{ihi}\ge1`$, or $`a_{ihi}=0`$ and $`Z_i=0`$ or $`X_i=0`$.

**Proof.** Expansion on $`W`$ gives the first equality and skew-adjointness gives the symmetry relation. Moving $`D`$ to the first entry gives $`a_{ihk}=s_k\langle Z_k,Z_i\rangle/\Vert H\Vert`$ when $`H\ne0`$. If $`Z_k=0`$, then the coefficient vanishes. Otherwise it is zero off the diagonal, and on the diagonal it is positive unless $`s_k=0`$, in which case $`X_k=0`$. If $`H=0`$, then $`D=0`$ implies each index has at least one zero vector, by the relations of the paired directions lemma. Choose a common positive upper bound for the reciprocals of twice the positive diagonal coefficients. $`\square`$
