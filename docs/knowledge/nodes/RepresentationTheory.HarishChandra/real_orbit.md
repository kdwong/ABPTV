---
id: harish_chandra.real_orbit
title: Differentiation of a real coefficient on a compact orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.orbit_maximum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.RealOrbit
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.real_orbit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Differentiation of a real coefficient on a compact orbit

**Lemma.** Write $`y(k)=\mathrm{Ad}(k^{-1})a`$ on the compact
real form. Suppose that $`q`$ is a complex linear form with $`q(y(k))`$
real for every $`k`$. For every compact tangent basis vector $`Z_j`$,
$`q([Z_j,y(k)])`$ is real.

**Proof.** Restrict the regular coefficient to the tangent curve at
$`k`$ in direction $`Z_j`$. The imaginary part of this restriction
vanishes identically. Its derivative at zero is
$`-\mathrm{Im}q([Z_j,y(k)])`$. $`\square`$
