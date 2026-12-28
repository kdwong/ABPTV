---
id: harish_chandra.parabolic_real_structure
title: Stability of a parabolic under a real structure
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_nilradical
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicRealStructure
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.conjugates_radical
  - Langlands.HarishChandra.Parabolic.Opposite.conjugates_parabolic
---

# Stability of a parabolic under a real structure

**Proposition.** Let $`a`$ define a pair of opposite parabolics with common Levi $`\mathfrak l`$. Suppose a conjugate-linear Lie map $`S`$ fixes $`a`$ and carries the Levi to itself by a conjugate-linear map $`D`$. Then $`S`$ preserves each nilradical, preserves both parabolics, and commutes with the projection to the Levi in the sense that $`rS=Dr`$ on each embedded parabolic.

**Proof.** A positive real eigenvalue of $`\mathrm{ad}a`$ is fixed by conjugation. Since $`Sa=a`$ and $`S`$ respects brackets, $`S`$ preserves its eigenspace. These eigenspaces span the positive radical. The same argument with $`-a`$ deals with the negative radical. Apply $`S`$ to the sum of the radical and Levi components of each element of the parabolic. $`\square`$
