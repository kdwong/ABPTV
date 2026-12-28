---
id: unitary_shimura.dominant_shortest
title: The shortest translate into the dominant chamber
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.positive_parameter
- unitary_shimura.relative_long_element
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.DominantShortest
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.shortest_dominant
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_eq_of_signs
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The shortest translate into the dominant chamber

For every real parameter $`y`$ there exists a Weyl element $`w`$
with $`wy`$ dominant such that for every positive root $`\alpha`$

$$
 w\alpha<0\quad\Longleftrightarrow\quad
 \langle y,\alpha^\vee\rangle<0.
$$

Two Weyl elements with the same signs on the positive roots
are equal.

**Proof.** Let $`h`$ be linear and equal to one on all simple
roots. Maximize $`h(wy)`$ and, among the maximizers, minimize
the length. Reflection in a simple root proves dominance of
$`wy`$. For a positive root $`\alpha`$ with nonzero pairing, the
sign of $`w\alpha`$ follows by dominance. If the pairing vanishes,
the reflection $`s_\alpha`$ fixes $`y`$. A negative $`w\alpha`$
would give $`\ell(ws_\alpha)<\ell(w)`$ by the exchange theorem,
contrary to minimality. For uniqueness, if $`v,w`$ have the
same signs then $`vw^{-1}`$ preserves the positive system and
is the identity. $`\square`$
