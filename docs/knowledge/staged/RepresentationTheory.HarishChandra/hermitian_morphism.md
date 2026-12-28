---
id: harish_chandra.hermitian_morphism
title: Invariant sesquilinear forms and morphisms into a Hermitian dual
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_duality
- harish_chandra.hermitian_finite_dual
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianMorphism
  declarations:
  - Langlands.HarishChandra.dualityForm
  - Langlands.HarishChandra.IsHermitianDuality.morphism
  - Langlands.HarishChandra.IsHermitianDuality.invariant
---

# Invariant sesquilinear forms and morphisms into a Hermitian dual

**Proposition.** Suppose that the compact real form is Zariski dense, that $`U`$ spans $`\mathfrak g`$ over $`\mathbb C`$, and that $`D:W\to V^\vee`$ is a Hermitian duality. For every invariant sesquilinear form $`B`$ on $`V`$ there is a unique $`(\mathfrak g,K)`$-map $`T:V\to W`$ satisfying

$$
B(v,u)=D(Tv)(u).
$$

Conversely every such map defines an invariant sesquilinear form by this equation.

**Proof.** The finite-dual lemma for sesquilinear forms shows that $`B(v,-)`$ is in $`V^\vee`$. Put $`Tv=D^{-1}B(v,-)`$. This composition of two conjugate-linear maps is linear. The two invariance equations for $`B`$ and $`D`$ give equivariance on $`r(C)`$ and $`U`$. Rationality and density extend compact equivariance to $`K`$, and complex linearity extends infinitesimal equivariance to $`\mathfrak g`$. Injectivity of $`D`$ proves uniqueness. The converse follows by substitution into the defining equations of $`D`$. $`\square`$
