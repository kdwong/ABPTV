---
id: harish_chandra.normalized_hermitian_line
title: A Hermitian form canonically normalized at a vector
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.sesquilinear_diagonal
- harish_chandra.hermitian_morphism
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.NormalizedHermitianLine
  declarations:
  - Langlands.HarishChandra.IsHermitianDuality.form_line
  - Langlands.HarishChandra.IsInvariantSesquilinear.normalized
---

# A Hermitian form canonically normalized at a vector

**Theorem.** Assume the hypotheses of the proposition on Hermitian duality and morphisms. Suppose the space of morphisms $`V\to W`$ is spanned by a nonzero $`T`$. Put $`B(v,w)=D(Tv)(w)`$. Every invariant sesquilinear form on $`V`$ is a unique complex multiple of $`B`$. For every $`v_0`$ such that $`B(v_0,v_0)\ne0`$, the form

$$
 H(v,w)=\frac{B(v,w)}{B(v_0,v_0)}
$$

is the unique invariant sesquilinear form with $`H(v_0,v_0)=1`$. It is Hermitian and is independent of the nonzero scalar used to specify $`T`$.

**Proof.** The form $`B`$ is nonzero by injectivity of $`D`$. Every invariant sesquilinear form is obtained from a morphism $`cT`$ and thus equals $`\bar cB`$. The diagonal lemma gives a vector $`v_0`$ as in the assertion. The equation $`H(v_0,v_0)=1`$ specifies a unique multiple of $`B`$. The conjugate transpose $`H^*`$ is invariant and has the same value on $`v_0`$, whence $`H^*=H`$. The same uniqueness proves independence of scalar choices. $`\square`$
