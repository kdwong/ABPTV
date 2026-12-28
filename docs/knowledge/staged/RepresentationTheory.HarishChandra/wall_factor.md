---
id: harish_chandra.wall_factor
title: Every normalized adjacent value is induced from the wall Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induced_at_wall
- harish_chandra.induced_line_value
- harish_chandra.grading_line
- harish_chandra.finite_inducing
- harish_chandra.parabolic_stage
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallFactor
  declarations:
  - Langlands.HarishChandra.Parabolic.WallStage.factor
---

# Every normalized adjacent value is induced from the wall Levi

**Theorem.** Suppose the initial inducing representation is
irreducible and admissible and the direct source is finitely
generated at the specified parameter. Suppose a given operator
spans the regular specialization line at an adjacent wall, with
a common direction taking value one on all the wall coordinates.
Then the operator is induced at the wall.

**Proof.** Construct the two inner compact families by normalized
induction in the wall Levi. Induction in stages supplies the two
outer evaluation maps, with composites the direct evaluations.
Finite generation of the direct source implies finite generation
of its inner inducing module by surjectivity and the infinitesimal
Iwasawa sum. The opposite line theorem gives a nonzero regular
specialization on the inner line. The source on this line is
generically simple. Apply the preceding proposition to obtain
the required inner operator with its uniquely determined scalar.
$`\square`$
