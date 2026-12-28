---
id: harish_chandra.formal_opposite
title: An algebraic formal intertwiner for opposite parabolics
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.opposite_evaluation
- harish_chandra.formal_lift
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalOpposite
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.formal_opposite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An algebraic formal intertwiner for opposite parabolics

**Theorem.** Let two opposite parabolics have a common compact
realization of their normalized inductions along a spectral
line with regular direction. Assume the compact space is nonzero
and the ambient and Levi Lie algebras are reductive. There exists
a formal intertwiner from the first family to the second with
constant coefficient the identity.

**Proof.** The separating property forces the evaluation to be
nonzero. Use the formal evaluation at the opposite parabolic
and lift by compact Frobenius reciprocity. The zeroth coefficient
has the same evaluation as the identity and commutes with the
compact action. Separation gives the assertion. $`\square`$
