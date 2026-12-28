---
id: harish_chandra.minimal_generation
title: Finite generation of the standard induction by minimal comparison
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.reverse_pairing
- harish_chandra.leading_head
- harish_chandra.minimal_evaluation
- harish_chandra.minimal_pairings
- harish_chandra.jacquet_evaluation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.MinimalGeneration
  declarations:
  - Langlands.HarishChandra.Parabolic.minimal_generation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation of the standard induction by minimal comparison

**Theorem.** Let $`I=I_P(E,\nu)`$ be normalized algebraic induction, $`E`$ irreducible admissible, the twist invariant and trivial on the compact Lie algebra, and $`a`$ acting by $`\omega`$ on $`E`$. Let $`N`$ be the union of the positive nilpotent directions for $`a`$ in $`P`$ with nonzero root directions of the Levi, spanning a minimal nilradical. Suppose $`E^\vee`$ has nonzero coinvariants for the given Levi directions. Let $`M`$ span the opposite minimal nilradical. Suppose $`I`$ admits the minimal pairings and a reverse pairing for these directions. If the ordinary eigenforms of $`a`$ on $`I_P(E^\vee,-\nu)`$ modulo $`N`$ of weight in $`\rho_P(a)-\nu(a)-\omega-\mathbb R_{\ge0}`$ factor through evaluation, then $`I`$ has a greatest proper submodule and is finitely generated over $`U(\mathfrak g)`$.

**Proof.** Transport normalized evaluation on $`I_P(E^\vee,-\nu)`$ to $`I^\vee`$ by the contragredient equivalence. Its composition with a nonzero form on the specified Levi quotient gives an ordinary eigenform of weight $`\rho_P(a)-\nu(a)-\omega`$. The reverse pairing yields an eigenform on $`I/MI`$ of weight on the lower ray for $`-a`$. Forward comparison holds throughout the ray, so the preceding criterion applies. $`\square`$
