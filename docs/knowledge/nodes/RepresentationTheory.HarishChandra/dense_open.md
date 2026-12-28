---
id: harish_chandra.dense_open
title: Removing a hypersurface from a generic set
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_along
- harish_chandra.spectral_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.DenseOpen
  declarations:
  - Langlands.HarishChandra.IsGenericAlong.dense_open
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Removing a hypersurface from a generic set

Let $`S\subseteq\Omega`$ be generic along a fixed direction
and let $`d`$ be a polynomial nonzero at one point $`x`$.
Then $`S\cap\lbrace d\ne0\rbrace`$ is Zariski dense in $`\Omega`$.

**Proof.** If $`f`$ vanishes on this intersection, $`df`$
vanishes on $`S`$ and therefore on the whole space.
For each $`y`$ consider the line $`y+t(x-y)`$. The polynomial
$`d`$ on this line is nonzero at $`1`$ and has only finitely
many zeros. Thus $`f`$ vanishes identically on the line,
in particular at $`y`$. $`\square`$
