---
id: harish_chandra.joint_quotient_weight
title: Simultaneous weights on a subquotient and on the ambient space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.common_eigenform
- harish_chandra.normalize_extension
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JointQuotientWeight
  declarations:
  - Langlands.HarishChandra.Jacquet.vector_of_joint_form
  - Langlands.HarishChandra.Jacquet.form_of_relative_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simultaneous weights on a subquotient and on the ambient space

**Lemma.** Let commuting endomorphisms preserve a finite-dimensional subspace $`W`$. If a linear form is nonzero on $`W`$ and is a simultaneous eigenform there, then its joint weight occurs on a common eigenvector in $`W`$. Consequently, let $`U,L`$ be invariant subspaces with $`L`$ of finite codimension. A common eigenform on $`U`$ annihilating $`U\cap L`$ gives a nonzero common eigenform of the same weight on the whole space vanishing on $`L`$.

**Proof.** Choose a minimal invariant subspace $`W'`$ of $`W`$ on which the given form is nonzero. Take a common eigenvector $`v`$ in $`W'`$. If its weight $`c`$ for one operator $`A`$ differs from the prescribed weight, then $`(A-c)W'`$ is invariant and the form is still nonzero on it. This contradicts minimality because $`A-c`$ has nonzero kernel on $`W'`$.

For the second assertion extend the form by zero on $`L`$. Within $`L^\perp`$ the forms satisfying all the eigenvalue equations on $`U`$ constitute a finite-dimensional invariant space for the transposes. Evaluation at a suitable vector in $`U`$ is a simultaneous eigenform there. Apply the first assertion. $`\square`$
