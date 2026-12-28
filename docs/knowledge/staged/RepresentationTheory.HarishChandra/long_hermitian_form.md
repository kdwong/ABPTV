---
id: harish_chandra.long_hermitian_form
title: The Hermitian form on the irreducible image of a long operator
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.normalized_hermitian_line
- harish_chandra.hermitian_descent
- harish_chandra.unitarity_on_quotient
- harish_chandra.real_directions_span
- harish_chandra.radical_socle
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.LongHermitianForm
  declarations:
  - Langlands.HarishChandra.IsHermitianDuality.long_hermitian_form
---

# The Hermitian form on the irreducible image of a long operator

**Theorem.** Let $`I,O`$ be rational modules of an algebraic pair with $`\mathfrak g=\mathbb C\otimes_{\mathbb R}\mathfrak g_0`$ and a dense compact real form. Let $`D:O\to I^\vee`$ be a Hermitian duality. Suppose $`0\ne T:I\to O`$ spans the space of morphisms. Let $`q:I\to L`$ be any surjective morphism with $`\ker q=\ker T`$. Put $`B(v,w)=D(Tv)(w)`$. There is a vector $`u`$ with $`B(u,u)\ne0`$. For every such $`u`$ the form

$$
 H(v,w)=B(v,w)/B(u,u)
$$

is invariant Hermitian with radical $`\ker T`$. Every invariant sesquilinear form $`A`$ on $`I`$ equals $`A(u,u)H`$. The form $`H`$ descends to a unique nondegenerate invariant Hermitian form on $`L`$. Moreover $`L`$ is unitarizable if and only if $`H`$ is positive semidefinite. For a long operator with simple image and kernel the radical of $`I`$, this applies to the head and to every simple quotient.

**Proof.** The real directions span the complexified Lie algebra. Apply the theorem on the normalized Hermitian line. Its formula and injectivity of $`D`$ show that $`H(v,-)=0`$ if and only if $`Tv=0`$. Apply Hermitian descent to $`q`$ and the proposition on the sign of the quotient form. In the long-operator case, every simple quotient has the same kernel by the greatest proper submodule property. $`\square`$
