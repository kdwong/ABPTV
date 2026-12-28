---
id: harish_chandra.finite_by_translates
title: Finite-dimensionality from a finite space of infinitesimal translates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_samples
- harish_chandra.finite_map_orbit
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteByTranslates
  declarations:
  - Langlands.HarishChandra.Orbit.finite_by_translates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite-dimensionality from a finite space of infinitesimal translates

**Proposition.** Let $`V`$ be rational for an affine group $`K`$ with finite-dimensional Lie algebra and $`q:V\to E`$ a linear map with $`E`$ finite-dimensional. Suppose the maps $`q\rho(k)`$ separate vectors. Let $`M`$ be a subspace of $`V`$ whose inclusion belongs to a finite-dimensional subspace $`U\subseteq\mathrm{Hom}(M,V)`$ stable under the action on the target of $`\mathfrak k`$. Then $`M`$ is finite-dimensional.

**Proof.** Take the finite set $`F`$ of the preceding proposition. The map

$$
 M\longrightarrow\prod_{g\in F}\mathrm{Hom}(U,E),
 \qquad x\longmapsto \big(T\longmapsto q(\rho(g)Tx)\big)_{g\in F}
$$

is injective. Indeed, for an element of its kernel, apply the preceding proposition to $`\lbrace Tx:T\in U\rbrace`$. Every map $`q\rho(k)`$ then vanishes on $`x`$, since $`U`$ contains the inclusion. The separation assumption gives $`x=0`$. The displayed target is finite-dimensional. $`\square`$
