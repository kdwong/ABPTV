---
id: harish_chandra.hermitian_duality
title: Hermitian duality over real directions
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_finite_dual
- harish_chandra.tensor_dual
- unitary_shimura.invariant_hermitian_forms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDuality
  declarations:
  - Langlands.HarishChandra.IsHermitianDuality
  - Langlands.HarishChandra.IsInvariantSesquilinear
---

# Hermitian duality over real directions

**Definition.** Let $`V,W`$ be algebraic $`(\mathfrak g,K)`$-modules, let $`r:C\to K`$ be a compact real form and let $`U\subset\mathfrak g`$ be a set of real infinitesimal directions. A Hermitian duality between $`W`$ and $`V`$ is a conjugate-linear bijection $`D:W\to V^\vee`$ such that for all $`w\in W`$, $`v\in V`$, $`c\in C`$ and $`X\in U`$,

$$
 D(r(c)w)(r(c)v)=D(w)(v),\qquad
 D(Xw)(v)+D(w)(Xv)=0.
$$

Here $`V^\vee`$ denotes the finite contragredient. An invariant sesquilinear form on $`V`$ is a form $`B:V\times V\to\mathbb C`$, conjugate linear in the first variable and linear in the second, satisfying the two analogous equations with both arguments in $`V`$. The Hermitian symmetry of $`B`$ is a separate condition.
