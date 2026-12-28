---
id: harish_chandra.wall_generation
title: Finite generation in all chambers and inside every wall Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_chains
- harish_chandra.affine_sections
- harish_chandra.generic_chain
- harish_chandra.generic_wall
- harish_chandra.finite_length_transfer
- harish_chandra.finite_wall
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallGeneration
  declarations:
  - Langlands.HarishChandra.Parabolic.wall_generation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation in all chambers and inside every wall Levi

**Theorem.** Let $`E`$ be an irreducible admissible Levi module. Consider an affine family of compatible twists, with compact realizations of all chambers. Assume each chamber is reached from the initial chamber by an increasing chain of adjacent pairs, with the wall stage identities and a linear wall parameter taking the value one on the common direction. At a fixed parameter, suppose the initial normalized induction and the induction from the contragredient with negative twist are finitely generated over $`U(\mathfrak g)`$. Then every chamber is finitely generated over $`U(\mathfrak g)`$ at this parameter and every adjacent pair admits the factorization in stages with finitely generated inner source.

**Proof.** The initial compact realization has finite length by the two chain conditions. Along any increasing chain the stage identities give a generic equivalence from the initial chamber to the final chamber of the chain. The exceptional set is countable on each line in the fixed direction. Its complement determines polynomial values at the chosen point. The joint operators preserve polynomial sections by the affine induction formula. Apply finite generation by comparison and then descend finite generation to the inner source at each wall. $`\square`$
