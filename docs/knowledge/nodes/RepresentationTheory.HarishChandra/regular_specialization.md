---
id: harish_chandra.regular_specialization
title: Regular specializations of algebraic intertwiners
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_values
- harish_chandra.regular_vectors
- harish_chandra.finite_multiplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularSpecialization
  declarations:
  - Langlands.HarishChandra.IsRegularSpecialization
  - Langlands.HarishChandra.IsRegularSpecialization.identity
  - Langlands.HarishChandra.IsRegularSpecialization.smul
  - Langlands.HarishChandra.IsRegularSpecialization.comp
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular specializations of algebraic intertwiners

**Definition.** Let $`R`$ be a complex subalgebra of the functions on a set $`\Omega`$. Fix $`S\subseteq\Omega`$ and $`x\in\Omega`$. Let $`V_z,W_z`$ be families of algebraic pair modules with fixed underlying compact actions. A simultaneous morphism $`U:V_x\to W_x`$ is a *regular specialization along* $`S`$ if a family $`A_z`$ of compact intertwiners is infinitesimally equivariant on $`S`$ and, for all $`v\in V`$ and $`\ell\in W^*`$, the function $`\ell(A_zv)`$ has [[node:harish_chandra.regular_values|regular value]] $`\ell(Uv)`$ at $`x`$.

**Proposition.** Identities are regular specializations, and multiplication by any complex scalar preserves this property. For a reductive compact algebraic group, composition preserves the property if the first source is rational and the intermediate compact module is admissible.

**Proof.** Take the constant identity family or multiply the given family by the indicated scalar. For a composition $`B_z A_z`$, the vectors $`A_zv`$ lie in a fixed finite-dimensional subspace by [[node:harish_chandra.finite_multiplicity|finite multiplicity]]. Apply [[node:harish_chandra.regular_vectors|regularity of the pairing]] to these vectors and $`\ell B_z`$. Equivariance on $`S`$ follows by composition. $`\square`$
