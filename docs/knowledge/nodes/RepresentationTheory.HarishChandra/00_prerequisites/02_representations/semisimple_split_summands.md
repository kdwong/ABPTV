---
id: unitary_shimura.semisimple_split_summands
title: Irreducible summands detecting a nonzero vector
kind: proposition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses: []
verification:
  alignment: pending
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicitySummands
  declarations:
  - Langlands.RealCoveringGroups.exists_irreducible_split_intertwiner_of_ne_zero
---

# Irreducible summands detecting a nonzero vector

A complex representation of a group is **semisimple** if every invariant complex subspace admits an invariant complement.

**Proposition.** Let $`H`$ be a group, let $`V`$ be a complex vector space, and let $`\rho`$ be a semisimple representation of $`H`$ on $`V`$. For every $`v\in V\setminus\lbrace0\rbrace`$, there exist an irreducible complex representation $`\tau`$ of $`H`$ on a vector space $`S`$ and intertwining maps $`i\colon S\to V`$ and $`p\colon V\to S`$ such that $`p\circ i=\mathrm{id}_S`$ and $`p(v)\ne0`$.

**Proof.** By semisimplicity, choose an isomorphism $`E\colon V\to\bigoplus_{\alpha\in A}S_\alpha`$ of $`H`$-representations, where each $`S_\alpha`$ is irreducible. Since $`E(v)\ne0`$, there is $`\alpha\in A`$ whose coordinate in $`E(v)`$ is nonzero. Let $`j_\alpha`$ and $`\pi_\alpha`$ be the coordinate inclusion and projection. Set $`S=S_\alpha`$, $`i=E^{-1}\circ j_\alpha`$, and $`p=\pi_\alpha\circ E`$. These maps intertwine the actions, $`p\circ i=\pi_\alpha\circ j_\alpha=\mathrm{id}_S`$, and $`p(v)=\pi_\alpha(E(v))\ne0`$. This completes the proof.
