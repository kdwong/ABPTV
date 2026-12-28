---
id: harish_chandra.parabolic_pairing
title: Ordinary comparison from parabolic restriction and graded pairings
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.paired_exponents
- harish_chandra.jacquet_ordinary
- harish_chandra.jacquet_roots
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ParabolicPairing
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.ordinary_comparison
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary comparison from parabolic restriction and graded pairings

**Proposition.** For opposite parabolics suppose that for every submodule $`C`$, both $`C/\bar{\mathfrak n}C`$ and $`C^\vee/\mathfrak n C^\vee`$ are Harish-Chandra modules for the Levi, and the locally finite completions admit a graded pairing. Then every ordinary exponent for $`-a`$ on the first module determines an ordinary exponent on its lower ray for $`a`$ on the second.

**Proof.** The opposite gradings are central and fixed by the compact Levi. Their actions on the two parabolic restrictions are therefore algebraic by finite dimensionality of the endomorphism spaces. Homogeneous generators and the full nilradicals give identical filtrations. The comparison theorem for duals of submodules applies. $`\square`$
