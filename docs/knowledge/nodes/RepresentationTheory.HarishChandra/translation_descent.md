---
id: harish_chandra.translation_descent
title: Removing denominators by right translation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.orbit_denominator
- harish_chandra.tangent_ideal
- harish_chandra.orbital_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TranslationDescent
  declarations:
  - Langlands.HarishChandra.Orbit.translation_descent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Removing denominators by right translation

**Theorem.** Let $`A`$ be a finitely generated right translation
invariant subalgebra of the regular functions on $`K`$. Suppose
finitely many derivations from right translation span every
tangent space of $`\mathrm{Spec}A`$ at a complex point.
Every regular $`f`$ on $`K`$ constant on fibres of the map to this
spectrum lies in $`A`$.

**Proof.** Each translate is constant on fibres. Let $`I`$ consist
of the elements of $`A`$ which multiply every translate into $`A`$.
It is a translation invariant ideal. Indeed translating a product
of a denominator and a translate has the same form, and translations
are invertible. Consequently all the derivations preserve $`I`$.
If $`I`$ is proper, choose a maximal ideal containing it and a
minimal prime below that ideal. The tangent criterion puts $`I`$
inside the prime. The common denominator proposition contradicts
this inclusion. Thus $`1\in I`$. $`\square`$
