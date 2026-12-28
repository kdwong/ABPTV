---
id: unitary_shimura.standard_line_image
title: Algebraic factorization and the Langlands quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.rational_cocycle
- unitary_shimura.standard_line
- harish_chandra.compact_comparison
- harish_chandra.evaluation_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardLineImage
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.standard_line_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Algebraic factorization and the Langlands quotient

Consider all parabolic inductions with a fixed Levi and a fixed
irreducible admissible inducing module on an affine grading
line. Assume the chamber inequalities, the
adjacent induction in stages and weight filtrations, and the
nonzero ordinary coinvariants of the inducing module. At the
two ends assume the ordinary exponent bounds and leading
pairings of the Jacquet comparison theorem. Then the standard
operators can be chosen coherently on all increasing
intervals. Every increasing product between the end chambers
equals the same nonzero operator. Its image is irreducible and
is the unique irreducible quotient over the source. Every
nonzero submodule of the target contains the image. Its kernel
contains every proper submodule, and it spans the entire
space of morphisms between the two end modules.

Moreover the increasing operators are the regular values of
one rational cocycle on all ordered pairs.

**Proof.** A nonzero form on the inducing coinvariants gives
a nonzero eigenform on the last chamber by evaluation. Apply
the factorization theorem along the line.
Use the rational normalization theorem with the initial chamber. Its long operator
is nonzero since the initial and final chambers are comparable.
Apply the compact comparison theorem to this operator.
$`\square`$
