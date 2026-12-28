---
id: harish_chandra.dual_simplicity
title: Irreducibility of the admissible contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.simple_socle
- harish_chandra.dual_separation
- harish_chandra.tensor_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSimplicity
  declarations:
  - Langlands.HarishChandra.dual_nontrivial
  - Langlands.HarishChandra.dual_irreducible
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Irreducibility of the admissible contragredient

**Proposition.** Let $`V`$ be an irreducible admissible $`(\mathfrak g,K)`$-module for a Harish-Chandra pair with reductive $`K`$. Its finite contragredient $`V^\vee`$ is nonzero and irreducible.

**Proof.** Finite functionals separate points, so $`V^\vee\ne0`$. Let $`S`$ be a proper submodule of $`V^\vee`$. Separation in the finite dual of $`V^\vee`$ and the isomorphism $`V\simeq(V^\vee)^\vee`$ give a nonzero vector $`v\in V`$ annihilated by $`S`$. The annihilator of $`S`$ in $`V`$ is stable under $`K`$ and $`\mathfrak g`$ by the defining formulas for the contragredient. Irreducibility of $`V`$ implies this annihilator is all of $`V`$, whence $`S=0`$. $`\square`$
