---
id: unitary_shimura.cell_action
title: The action of a grading element on the factors of a Bruhat cell
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.bruhat_expansion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellAction
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.IsCellMap
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The action of a grading element on the factors of a Bruhat cell

**Definition.** Let $`R_i`$ for $`i`$ in a finite set $`S`$ and $`U`$ be unital complex associative algebras. Fix $`h_i\in R_i`$, $`h\in U`$, endomorphisms $`B,C`$ of complex vector spaces $`V,F`$, a subspace $`F_0\subseteq F`$, $`L\subseteq V`$ and $`c\in\mathbb C`$. A multilinear map

$$
 J:\prod_{i\in S} R_i\times U\times F\longrightarrow V
$$

satisfies the cell action identity if, for every $`z,u`$ and $`f\in F_0`$,

$$
 B J(z,u,f) - J(z,u,Cf) - cJ(z,u,f)
 \equiv J(z,[h,u],f)+\sum_{i\in S} J(z[i\mapsto[h_i,z_i]],u,f)\pmod L .
$$

Here $`z[i\mapsto v]`$ denotes replacement of the $`i`$-th coordinate by $`v`$. Taking the algebras $`R_i`$ to be the separate localizations at inversion root vectors gives the diagonal infinitesimal action on the tensor product of the localized factors, the enveloping algebra and the twisted Levi module, followed by passage to a subquotient.
