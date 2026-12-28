---
id: harish_chandra.induction_bounds
title: Uniform ordinary exponents on all submodules of normalized induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induction_traces
- harish_chandra.refined_bounds
- harish_chandra.compact_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.InductionBounds
  declarations:
  - Langlands.HarishChandra.Parabolic.induction_bounds
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform ordinary exponents on all submodules of normalized induction

**Theorem.** Let $`I_P(E,\nu)`$ be normalized algebraic parabolic induction from irreducible admissible Levi data with $`\nu`$ compact-invariant and trivial on the compact Lie algebra. Assume the symmetric decomposition and compact stabilizer and orthogonality conditions of the grading line theorem for an opposite splitting. Assume the infinitesimal Iwasawa decomposition for a minimal nilradical and a regular refinement of its grading $`H`$. There are real $`b,c`$ such that the ordinary exponents of $`H`$ on every submodule of $`I_P(E,\nu)`$ have real parts in $`[b,c]`$.

**Proof.** Compact reciprocity gives finite multiplicities. Apply the regular refinement theorem to the scalarity of the covariant traces on normalized induction. $`\square`$
