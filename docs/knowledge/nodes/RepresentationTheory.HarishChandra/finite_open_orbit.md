---
id: harish_chandra.finite_open_orbit
title: Finiteness of an algebraic orbit with open stabilizer
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_functions
- harish_chandra.orbital_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteOpenOrbit
  declarations:
  - Langlands.HarishChandra.Orbit.finite_orbit_of_locus
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finiteness of an algebraic orbit with open stabilizer

**Lemma.** Let a group $`K`$ of complex points of an affine algebraic group act linearly on $`V`$, and let $`v\in V`$. Suppose $`t`$ is a regular function with $`t(1)=1`$ and $`kv=v`$ whenever $`t(k)\ne0`$. Then the orbit $`Kv`$ is finite.

**Proof.** Choose $`k_x`$ with $`k_xv=x`$ for each $`x\in Kv`$. The functions $`f_x(k)=t(kk_x)`$ lie in a single finite-dimensional space by regularity. Evaluation at $`k_y^{-1}`$ gives $`f_x(k_y^{-1})=\delta_{xy}`$. Hence the functions form a linearly independent family and there are only finitely many of them. $`\square`$
