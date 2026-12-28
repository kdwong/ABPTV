---
id: harish_chandra.regular_frame_action
title: Regular continuation of the orthogonal matrices from a compact real form
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_frame_action
- harish_chandra.compact_form_restriction
- harish_chandra.dual_real_path
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularFrameAction
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.regular_real_coefficient
  - Langlands.HarishChandra.Jacquet.CompactRealForm.orthogonal_directions
---

# Regular continuation of the orthogonal matrices from a compact real form

**Lemma.** Let $`K`$ be a complex affine group with compact real form $`K_0`$, and let $`(\rho,V)`$ be a rational representation. For any real linear form $`f`$ on $`V`$ and $`v\in V`$, the real function $`k\mapsto f(\rho(k)v)`$ on $`K_0`$ is the restriction of a regular complex function on $`K`$.

Suppose $`U`$ is a $`K_0`$-invariant real subspace with a $`K_0`$-invariant inner product. Let $`(Z_i)`$ be an orthonormal basis of $`U`$ padded by zero vectors. For every $`k\in K`$ there is a complex orthogonal matrix $`(c_{ij}(k))`$ satisfying $`\rho(k)Z_i=\sum_j c_{ij}(k)Z_j`$.

**Proof.** The complex linear form $`f(v)-\mathrm i f(\mathrm i v)`$ has real part $`f`$. Its coefficient is regular, and on the compact real form the conjugate of a regular function is the restriction of another regular function. Taking the half sum proves the first assertion.

Apply the first assertion to the coefficients of the real orthogonal matrices of the preceding lemma. Both the orthogonality equations and the expansions, tested against all complex linear forms, are equalities of regular functions. They hold on the Zariski dense compact real form and thus hold everywhere. $`\square`$
