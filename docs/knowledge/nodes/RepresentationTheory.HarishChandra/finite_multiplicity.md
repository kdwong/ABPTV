---
id: harish_chandra.finite_multiplicity
title: Finite multiplicities for arbitrary finite rational modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.isotypic
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
  declarations:
  - Langlands.HarishChandra.finite_intertwining
  - Langlands.HarishChandra.finite_images
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite multiplicities for arbitrary finite rational modules

**Proposition.** Let $`H`$ be a complex reductive algebraic group and let
$`E`$ be an $`H`$-module with finite multiplicities of irreducible rational
representations. For every finite-dimensional rational $`H`$-module $`U`$,
the space $`\mathrm{Hom}_H(U,E)`$ is finite-dimensional.

**Proof.** The zero module is immediate. For $`U`$ simple, choose finite
coordinates for $`U`$ and apply the definition of finite multiplicities.
The coordinate isomorphism induces an isomorphism of the intertwining
spaces by precomposition. If $`U`$ is reducible and nonzero, write it as
a direct sum of a nonzero proper invariant subspace and an invariant
complement using reductivity. Both summands are rational and have smaller
dimension. Restriction to the summands embeds the intertwining space in
the product of their intertwining spaces. Induction on the dimension
concludes the proof. $`\square`$

**Corollary.** Let $`V`$ be a rational $`H`$-module. For every $`v\in V`$
there exists a finite-dimensional subspace $`S\subset E`$ containing $`A v`$
for every $`A\in\mathrm{Hom}_H(V,E)`$. In particular the same $`S`$
works for a family of homomorphisms of pairs whose infinitesimal actions
depend on a parameter and whose compact actions are fixed.

**Proof.** Choose a finite-dimensional $`H`$-submodule $`U`$ of $`V`$ containing
$`v`$. Take $`S`$ to be the image of evaluation at $`v`$ on
$`\mathrm{Hom}_H(U,E)`$. This space is finite-dimensional by the
proposition. Restrict every $`A`$ to $`U`$ to obtain the assertion. $`\square`$
