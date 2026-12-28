---
id: harish_chandra.induced_specialization
title: Parabolic induction preserves regular specialization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_frobenius
- harish_chandra.regular_evaluation
- harish_chandra.regular_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.InducedSpecialization
  declarations:
  - Langlands.HarishChandra.Parabolic.induced_specialization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Parabolic induction preserves regular specialization

**Theorem.** Let $`E_z,F_z`$ be families of Levi modules with fixed compact actions. Suppose $`U:E_x\to F_x`$ is a regular specialization along $`S`$. Let $`V_z`$ carry a fixed compact Levi evaluation $`p:V\to E`$ which is infinitesimally equivariant for the normalized inducing action at every $`z`$. Suppose $`W_z`$ is a full compact realization of the normalized induction from $`F_z`$, with evaluation $`q`$ and the same parameter for the outer twist. Assume the compact representation on $`W`$ is admissible and $`\mathfrak g=\mathfrak p+\mathfrak k`$. Then there is a unique $`T:V_x\to W_x`$ with $`qT=Up`$. This map is a regular specialization along $`S`$.

**Proof.** By [[node:harish_chandra.compact_frobenius|Frobenius reciprocity]] the map $`Up`$ lifts uniquely. Lift $`A_zp`$ in the same way on $`S`$, where $`A_z`$ is a family specializing to $`U`$. The twist is the same on both sides, so $`A_z`$ commutes with both twisted actions. Each coefficient obtained by applying $`q`$ to the lifts specializes by the defining identity for $`A_z`$. By [[node:harish_chandra.regular_evaluation|the evaluation criterion]], every coefficient specializes to that of $`T`$. $`\square`$
