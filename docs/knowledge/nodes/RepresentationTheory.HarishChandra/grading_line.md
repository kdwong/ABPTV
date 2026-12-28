---
id: harish_chandra.grading_line
title: An affine line in the direction of a split grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.symmetric_orbit
- harish_chandra.killing_direction
- harish_chandra.generic_semisimple
- harish_chandra.opposite_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GradingLine
  declarations:
  - Langlands.HarishChandra.Parabolic.IsGradingLine
  - Langlands.HarishChandra.Parabolic.IsGradingLine.coordinates
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.generic_chamber
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.opposite_line
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An affine line in the direction of a split grading

**Definition.** Let $`a`$ be a grading for opposite parabolics and
$`\eta=\kappa(a,-)`$. We consider affine lines of inducing characters
with slope $`\eta|_{\mathfrak l}`$. Assume the symmetric decomposition,
$`\eta(\mathfrak k)=0`$, and equality of the full stabilizer with the
compact Levi.

**Theorem.** Suppose the inducing module is irreducible and admissible.
For each compact parabolic family on the line with the same Levi, the induced representations are
irreducible outside a countable set. For opposite parabolics at
any parameter with finitely generated source, the regular values
of rational families of intertwining operators form a line.

**Proof.** For a parabolic with another grading $`c`$ the element $`a`$
commutes with $`c`$. The slope therefore vanishes on its radical
by invariance of the Killing form. Semisimplicity of the grading
and the theorem on regular functions of the symmetric orbit give
generic irreducibility. For the opposite endpoints use existence
and uniqueness of regular specializations. $`\square`$
