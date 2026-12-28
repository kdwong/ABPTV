---
id: harish_chandra.homogeneous_coordinates
title: Dimension of a simultaneous eigenspace from homogeneous coordinates
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.determinant_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.HomogeneousCoordinates
  declarations:
  - Langlands.HarishChandra.Parabolic.homogeneous_coordinates
---

# Dimension of a simultaneous eigenspace from homogeneous coordinates

**Proposition.** Let $`D_y`$ be a family of complex endomorphisms indexed by the real dual of a real vector space $`X`$. Suppose $`f_i`$ are finitely many simultaneous eigenvectors of respective eigenvalues $`-y(\gamma_i)`$, with $`\gamma_i\in X`$. Assume $`r_j(f_i)=\delta_{ij}`$ for linear functionals $`r_j`$. If the common eigenspace of eigenvalues $`-y(\gamma)`$ is contained in the span of the $`f_i`$, its dimension is the number of indices $`i`$ with $`\gamma_i=\gamma`$.

**Proof.** On the indicated span, $`r_i D_y=-y(\gamma_i)r_i`$, as one sees on the generators. For an eigenvector $`v`$ in the given common eigenspace, $`r_i(v)\ne0`$ implies $`y(\gamma_i)=y(\gamma)`$ for every $`y`$. Thus $`\gamma_i=\gamma`$. The coordinate expansion of $`v`$ shows that the $`f_i`$ of weight $`\gamma`$ span. Their independence follows on applying the $`r_j`$. $`\square`$
