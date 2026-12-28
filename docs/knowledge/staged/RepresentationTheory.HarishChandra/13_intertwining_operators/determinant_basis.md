---
id: unitary_shimura.determinant_basis
title: A basis and projection for the determinant in the Iwasawa expansion
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_radicals
- unitary_shimura.restricted_perturbation
- harish_chandra.spectral_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.DeterminantBasis
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.determinant_basis
---

# A basis and projection for the determinant in the Iwasawa expansion

**Proposition.** Let $`A`$ be a split Cartan map, and let $`\delta`$ be positive on every simple root. Assume that the minimal radicals and the split centralizer span $`\mathfrak g`$. Let $`N`$ consist of homogeneous vectors of positive restricted weights, and write the opposite radical as the span of the $`X_j`$ with $`\gamma_j\ne0`$, where

$$
[A(y),X_j]=-y(\gamma_j)X_j.
$$

Assume that each nonzero $`\gamma_j`$ is a positive multiple of a positive root of the reduced system and that $`r_j(X_i)=\delta_{ij}`$.

There exist a basis $`(f_i)`$ of the negative spectral subspace $`W`$ of $`\mathrm{ad}\thinspace A(\delta)`$, positive roots $`\alpha_i`$, positive numbers $`c_i`$, and a coordinate projection $`p`$ dual to this basis with the following properties.

$$
[A(y),f_i]=-c_i y(\alpha_i) f_i,\qquad
[A(y),\ker p]+[N,\ker p]\subseteq\ker p,\qquad
[X_j,W]\subseteq W.
$$

**Proof.** Enumerate the indices with $`\gamma_j\ne0`$. Their vectors are independent by duality. They span the negative spectral subspace by the three spectral summands lemma. Project along the nonnegative spectral subspace and use the indicated coordinate forms. The bracket adds eigenvalues, and the split directions commute with $`A(\delta)`$. This proves both stability statements. $`\square`$
