---
id: harish_chandra.parallel_lines
title: Restriction and translation of the parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.grading_line
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.ParallelLines
  declarations:
  - Langlands.HarishChandra.Parabolic.IsGradingLine.translate
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.pullback
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Restriction and translation of the parameter

Let $`\nu`$ depend affinely on a complex parameter space.
If its restriction to one linear direction is a grading line,
all parallel translates are grading lines for the same element.
The compact evaluation identities for a family restrict under
every change of parameters.

**Proof.** Subtraction of the constant term on the translated
line gives precisely the original slope. All other grading
conditions are independent of the constant term. Restrict
the evaluation identities by substitution. $`\square`$
