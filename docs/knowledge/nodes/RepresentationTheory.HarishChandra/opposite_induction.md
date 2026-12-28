---
id: harish_chandra.opposite_induction
title: Existence for opposite normalized inductions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.grading_character
- harish_chandra.grading_line
- harish_chandra.finite_generation_equiv
- harish_chandra.is_compact_family
- harish_chandra.intertwiner_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.OppositeInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.opposite_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Existence for opposite normalized inductions

**Theorem.** Let $`P,\bar P`$ be opposite parabolics with a common Levi in a symmetric pair. Let $`a`$ be a positive grading whose Killing functional vanishes on $`\mathfrak k`$ and has compact stabilizer equal to the compact Levi. For any irreducible admissible Levi module $`E`$ and invariant character $`\nu`$ trivial on the compact Levi algebra, if $`I_P(E,\nu)`$ is finitely generated then

$$
\mathrm{Hom}_{\mathfrak g,K}(I_P(E,\nu), I_{\bar P}(E,\nu))\ne0.
$$

**Proof.** Form the affine character line through $`\nu`$ with direction $`\kappa(a,-)`$. Use compact induction to realize both families on the same space of regular sections. Finite generation passes to the compact realization. The specialization theorem along this line gives a nonzero operator at zero. Conjugating by the two equivalences with the normalized inductions preserves nonvanishing. $`\square`$
