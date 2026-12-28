---
id: harish_chandra.simple_dual_coinvariants
title: Finite first coinvariants of a simple contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iwasawa_grading
- harish_chandra.dual_simplicity
- harish_chandra.dual_admissible
- harish_chandra.standard_finiteness
- harish_chandra.finite_coinvariants
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.SimpleDualCoinvariants
  declarations:
  - Langlands.HarishChandra.Osborne.IsIwasawa.simple_dual_coinvariants
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite first coinvariants of a simple contragredient

**Proposition.** Suppose $`E`$ is an irreducible admissible module for a reductive pair with the infinitesimal Iwasawa decomposition. If $`M`$ spans the image of the nilradical $`\mathfrak u`$, then the ordinary quotient $`E^\vee/ME^\vee`$ is finite dimensional.

**Proof.** The finite contragredient of $`E`$ is irreducible and admissible. Consequently it is generated over the enveloping algebra by a finite-dimensional compact submodule. Osborne's lemma gives finite generation over $`U(\mathfrak u)`$. The images of a finite set of generators span the asserted quotient, since the images of $`M`$ and of $`\mathfrak u`$ span the same space of operators. $`\square`$
