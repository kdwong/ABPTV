---
id: unitary_shimura.original_compact_cartan_contains_center
title: The original compact Cartan contains the base center
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_extension
- unitary_shimura.real_lie_simplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootConjugation
  declarations:
  - Langlands.RealCoveringGroups.center_le_original_compactCartanIntersection
  - Langlands.RealCoveringGroups.mem_global_center_iff_fixes_normalized_generators
verification:
  alignment: pending
---

# The original compact Cartan contains the base center

**Proposition.** Let $`G`$ be the real points of a split, algebraically
simply connected, geometrically almost-simple real algebraic group.
Let $`B`$ be the real points of a real geometric Borel subgroup, let
$`\theta`$ be the Cartan involution associated to a compact real form,
and put $`M=B\cap G^\theta`$. Then $`Z(G)\subseteq M`$.

**Proof.** Use the compatible split maximal torus from the construction
in [[node:unitary_shimura.pseudospherical_extension|Proposition 5.2]].
Its real points $`A`$ equal $`B\cap\theta(B)`$, and $`\theta`$ acts by inversion
on $`A`$. The centralizer of the time-one exponential of a regular
element of $`\mathrm{Lie}(A)`$ equals $`A`$, so $`Z(G)\subseteq A`$.
If $`z\in Z(G)`$, write $`z^2=\exp(Y)`$ for $`Y\in\mathrm{Lie}(A)`$.
The centralizer of $`\exp(Y)`$ equals the common centralizer of
$`\exp(tY)`$ for all $`t\in\mathbb R`$. Since $`\exp(Y)`$ is central, the
entire line is central and $`Y`$ belongs to the center of $`\mathrm{Lie}(G)`$.
The center of the Lie algebra vanishes by
[[node:unitary_shimura.real_lie_simplicity|real Lie simplicity]].
Thus $`z^2=1`$, so $`\theta(z)=z`$. This gives $`z\in M`$. $`\square`$
