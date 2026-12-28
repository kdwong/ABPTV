---
id: harish_chandra.negative_coordinates
title: Signed coordinates in a quotient space
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_linear_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.NegativeCoordinates
  declarations:
  - Langlands.HarishChandra.negative_coordinates
  - Langlands.HarishChandra.negative_coordinates_real
---

# Signed coordinates in a quotient space

**Lemma.** Let $`U`$ be a complex subspace of $`V`$ and let the images of the finite family $`(Z_j)`$ form a basis of $`V/U`$. Then there are complex linear forms $`r_j`$ on $`V`$ such that, for all $`x`$ and all scalar families $`(c_j)`$,

$$
x+\sum_j c_jZ_j\in U\quad\Longleftrightarrow\quad
c_j=r_j(x)\text{ for every }j.
$$

If a conjugate-linear map preserves $`U`$ and fixes the $`Z_j`$, each $`r_j`$ is real on the fixed vectors.

**Proof.** The spanning property gives existence of the coefficients and linear independence gives uniqueness. Addition and scalar multiplication of the corresponding identities give linearity. Applying the conjugate-linear map to the identity for a fixed vector and invoking uniqueness proves reality. $`\square`$
