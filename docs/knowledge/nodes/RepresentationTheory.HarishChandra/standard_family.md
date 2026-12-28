---
id: harish_chandra.standard_family
title: Regular opposite operators and the Langlands quotient in several variables
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.standard_value
- harish_chandra.compact_comparison
- harish_chandra.jacquet_comparison
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.standard_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular opposite operators and the Langlands quotient in several variables

Consider the normalized inductions for two opposite parabolics
on the common compact space, with irreducible admissible
inducing module. Let the character vary affinely on a
finite-dimensional complex vector space, in which one
direction is the Killing functional of the positive grading.
At $`x`$ suppose the ordinary exponent estimates and leading
pairings hold for the standard module and contragredient
of its opposite. There exists a nonzero long operator $`T`$
at $`x`$, regular in all variables on a set generic along
this direction. Its kernel is the greatest proper submodule,
its image is the least nonzero submodule and is irreducible,
and every morphism between the two endpoint modules is a
unique scalar multiple of $`T`$.

**Proof.** Apply the two comparison theorems using the
equivalences defined by compact evaluation. The resulting
nonzero map spans the morphism space and has the stated
kernel and image. Apply the theorem on the regular value
of a prescribed long operator to this map. $`\square`$
