---
id: harish_chandra.spectral_projection
title: Projection onto the negative subspace of an adjoint action
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.three_signs
- harish_chandra.determinant_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SpectralProjection
  declarations:
  - Langlands.HarishChandra.Parabolic.adjoint_eigenbracket
  - Langlands.HarishChandra.Parabolic.spectral_projection
---

# Projection onto the negative subspace of an adjoint action

**Lemma.** For $`H`$ in a complex Lie algebra, the bracket of two eigenvectors of $`\mathrm{ad}H`$ with eigenvalues $`\lambda,\mu`$ lies in the eigenspace of $`\lambda+\mu`$.

**Proof.** Apply the derivation identity for $`\mathrm{ad}H`$. $`\square`$

**Proposition.** Let $`f_i`$ be a finite family of eigenvectors of $`\mathrm{ad}H`$ of eigenvalues with negative real part, with linear functionals $`r_j`$ satisfying $`r_j(f_i)=\delta_{ij}`$. Suppose that the $`f_i`$, eigenvectors with positive real part, and a subspace of the zero eigenspace span the algebra. Then the $`f_i`$ span the negative subspace, the sum of the eigenspaces with negative real part. There is a linear map $`p`$ with $`p(f_i)_j=\delta_{ij}`$ whose kernel is stable under brackets with eigenvectors of nonnegative real part. The span of the $`f_i`$ is stable under brackets with eigenvectors of nonpositive real part.

**Proof.** The three spectral subspace lemma identifies the span of the $`f_i`$ with the negative subspace. The sum of the nonnegative eigenspaces is a complement by independence of eigenspaces and the spanning hypothesis. Project onto the negative subspace along this complement and apply the $`r_j`$. The coordinate identity on the span of the $`f_i`$ gives exactly the nonnegative subspace as kernel. The two bracket assertions follow from the preceding lemma. $`\square`$
