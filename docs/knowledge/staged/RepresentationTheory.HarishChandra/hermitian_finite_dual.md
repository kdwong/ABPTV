---
id: harish_chandra.hermitian_finite_dual
title: Algebraic finiteness of the covectors of an invariant sesquilinear form
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.inverse_coefficient
- harish_chandra.inverse_differential
- harish_chandra.tensor_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianFiniteDual
  declarations:
  - Langlands.HarishChandra.dual_invariant_of_dense
  - Langlands.HarishChandra.sesquilinear_image
---

# Algebraic finiteness of the covectors of an invariant sesquilinear form

**Lemma.** Let $`r:C\to K`$ have Zariski dense image, and let $`\rho`$ be a rational representation of $`K`$ on $`V`$. Every finite-dimensional subspace $`D\subset V^*`$ invariant under $`r(C)`$ is $`K`$-invariant for the contragredient action.

**Proof.** For $`f\in D`$ and $`v\in D^\perp`$ the function $`k\mapsto f(\rho(k^{-1})v)`$ is regular. It vanishes on $`r(C)`$, hence on $`K`$. The double annihilator of the finite-dimensional space $`D`$ equals $`D`$. $`\square`$

**Proposition.** A sesquilinear form $`B`$, conjugate linear in the first argument and invariant under $`r(C)`$, defines a conjugate-linear map $`V\to V^\vee`$, $`v\mapsto B(v,-)`$, with $`K`$-invariant image.

**Proof.** For every finite-dimensional rational submodule $`U`$ the image $`B(U,-)`$ is finite dimensional, and is $`r(C)`$-invariant by the given equality. Apply the preceding lemma and take the union of these images. $`\square`$
