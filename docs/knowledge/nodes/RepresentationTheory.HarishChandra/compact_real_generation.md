---
id: harish_chandra.compact_real_generation
title: Finite generation from a compact real form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_finite_sublevel
- harish_chandra.algebraic_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactRealGeneration
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.real_harish_chandra_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation from a compact real form

**Theorem.** Suppose the fixed Levi has a minimal Iwasawa decomposition and the compact directions of a compact real form transform orthogonally under $`K`$. Assume the adapted bracket and parabolic projection conditions of the finite-generation theorem. Then normalized induction of every irreducible admissible Levi module at every compatible character is a Harish-Chandra module.

**Proof.** The contragredient inducing module is irreducible and admissible. Its ordinary minimal coinvariants provide the finite-dimensional evaluation separating compact translates of the corresponding induction. Apply the theorem on bounded compact spectrum by averaging. The adapted Casimir estimate and the generation argument for induction now apply verbatim. Admissibility follows by compact restriction. $`\square`$
