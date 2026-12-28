---
id: harish_chandra.generic_along
title: Zariski density from parallel parameter lines
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.spectral_line
- harish_chandra.line_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong
  declarations:
  - Langlands.HarishChandra.IsGenericAlong
  - Langlands.HarishChandra.IsGenericAlong.mono
  - Langlands.HarishChandra.IsGenericAlong.inter
  - Langlands.HarishChandra.IsGenericAlong.iInter
  - Langlands.HarishChandra.polynomial_along
  - Langlands.HarishChandra.IsGenericAlong.dense
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Zariski density from parallel parameter lines

Call a set $`S`$ generic along $`a`$ if on every line
$`t\mapsto y+ta`$ only countably many parameters fall outside
$`S`$. The condition is preserved under passage to larger sets
and countable intersections. A polynomial vanishing on $`S`$
vanishes everywhere.

**Proof.** Countable unions of countable sets are countable.
Each linear form restricted to such a line is affine in $`t`$,
so every polynomial restricts to a polynomial. Its zeros
include the complement of a countable set. Thus it vanishes
on the entire line, including at $`t=0`$. $`\square`$
