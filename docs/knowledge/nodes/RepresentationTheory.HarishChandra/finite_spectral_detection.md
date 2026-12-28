---
id: harish_chandra.finite_spectral_detection
title: A finite subspace of the dual detecting a Casimir interval
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_defect
- harish_chandra.dual_separation
- harish_chandra.compact_enlargement
- harish_chandra.orthogonal_casimir
- harish_chandra.casimir_sublevel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSpectralDetection
  declarations:
  - Langlands.HarishChandra.Casimir.finite_spectral_detection
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A finite subspace of the dual detecting a Casimir interval

**Lemma.** Let $`V`$ be an algebraic pair module and $`C`$ the compact Casimir of a family transforming orthogonally under $`K`$. Fix $`b\in\mathbb R`$ and a finite-dimensional $`K`$-stable subspace $`T\subseteq V^*`$. Suppose that every finite-dimensional $`K`$-submodule on which $`C`$ acts by a real scalar $`c\le b`$ and which is annihilated by $`T`$ is zero. Then $`V_{\le b}`$ is finite dimensional.

**Proof.** Put $`S=T^\perp`$ and choose a $`K`$-equivariant projection of $`V`$ onto $`S`$. It commutes with the compact differential and therefore with $`C`$. If $`x`$ is a $`c`$-eigenvector for $`c\le b`$, its projection belongs to the $`K`$-stable intersection $`S\cap\ker(C-c)`$. Local finiteness gives a finite-dimensional compact submodule in this intersection containing the projection. By hypothesis the projection vanishes. Consequently the projection vanishes on the sum $`V_{\le b}`$. Since it is the identity on $`S`$, evaluation on $`T`$ injects $`V_{\le b}`$ into $`T^*`$. $`\square`$
