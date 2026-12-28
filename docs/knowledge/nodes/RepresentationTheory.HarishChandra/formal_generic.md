---
id: harish_chandra.formal_generic
title: Nonzero morphisms at ordinary parameters
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.formal_equation
- harish_chandra.shift_functional
- harish_chandra.sequence_operator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalGeneric
  declarations:
  - Langlands.HarishChandra.Formal.generic_morphism
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonzero morphisms at ordinary parameters

**Theorem.** Consider two affine families on fixed rational compact
representations of a reductive compact algebraic group. Assume the
source has countable dimension and the target is admissible. If
there is a formal morphism with nonzero constant coefficient, then
at every parameter outside a countable set there is a nonzero
intertwining map of the two algebraic pair modules.

**Proof.** Choose a scalar coefficient $`d`$ nonzero in degree zero.
All scalar coefficient sequences lie in the span of a countable
set. Apply the proposition on linear specialization to this space
and $`d`$. For each parameter outside the exceptional set the
resulting operator is compact equivariant and infinitesimally
equivariant. Its chosen scalar coefficient equals one. $`\square`$
