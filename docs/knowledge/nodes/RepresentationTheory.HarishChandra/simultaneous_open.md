---
id: harish_chandra.simultaneous_open
title: Simultaneous isomorphisms over a dense open subset of the given set
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.operator_value
- harish_chandra.regular_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.SimultaneousOpen
  declarations:
  - Langlands.HarishChandra.IsRegularSpecialization.simultaneous_open
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simultaneous isomorphisms over a dense open subset of the given set

Fix a finite collection of families of modules irreducible
on $`S`$. For each of a prescribed set of ordered pairs suppose
that a nonzero regular specialization at $`x`$ is given over
$`S`$. There is one function $`d`$ in the coefficient algebra
with $`d(x)\ne0`$ such that all the chosen representatives
are isomorphisms on $`S\cap\lbrace d\ne0\rbrace`$.

**Proof.** Choose for each pair one coefficient with nonzero
specialized value. After clearing its denominator the numerator
is nonzero at $`x`$, and nonvanishing of this numerator on $`S`$
implies nonvanishing of the map. A nonzero morphism of simple
modules is an isomorphism. Multiply these finitely many
numerators. $`\square`$
