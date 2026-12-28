---
id: harish_chandra.finite_torsion
title: Finite order functionals for a nilradical
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.FiniteTorsion
  declarations:
  - Langlands.HarishChandra.Jacquet.finite_torsion
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite order functionals for a nilradical

**Proposition.** Suppose $`\mathcal N`$ is a set of endomorphisms of $`E`$ with finite-dimensional span and $`E/\mathcal N E`$ is finite-dimensional. Then the annihilator of $`\mathcal N^k E`$ in $`E^*`$ is finite-dimensional for every $`k\ge0`$.

**Proof.** Put $`U_k=(\mathcal N^k E)^\perp`$. The space $`U_0`$ is zero and $`U_1`$ is dual to $`E/\mathcal N E`$. The map $`U_{k+1}\to\mathrm{Hom}(\mathrm{span}\mathcal N,U_k)`$ sends $`f`$ to $`Y\mapsto fY`$, and its kernel is contained in $`U_1`$. Induction now proves the assertion. $`\square`$
