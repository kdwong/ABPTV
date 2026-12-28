---
id: unitary_shimura.tempered_relative
title: Strict relative exponents from the minimal tempered criterion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.ordinary_bound
- harish_chandra.induced_relative
- unitary_shimura.ordinary_slope_orbit
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedRelative
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.tempered_relative
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Strict relative exponents from the minimal tempered criterion

Assume the hypotheses of the ordinary bound and fix a complex Cartan refinement of the minimal parabolic in the derived algebra. Suppose that the compact action fixes its enveloping centre, that the minimal radical has a countable spanning family of split root vectors of nonnegative degrees at the grading element, and that the inducing module has nonzero minimal coinvariants. Assume compatibility of complex and restricted coroot projections.

**Theorem.** For the evaluation kernel $`U`$ there is a countable set $`\mathcal S`$ of pairs $`(c,b)`$ with $`\mathrm{Re}c>\mathrm{Re}\chi`$, and an uncountable parameter set on which every ordinary grading exponent of $`U/\mathfrak uU`$ belongs to $`\lbrace c+zb:(c,b)\in\mathcal S\rbrace`$.

**Proof.** By [[node:unitary_shimura.ordinary_slope_orbit]], every recurring split slope is a restricted Weyl translate of the inducing slope. Apply the ordinary bound. Equality in the bound forces equality of the grading exponent and agreement of all split slopes with the inducing slope. The theorem reducing relative exponents to ordinary weights now gives the strict assertion. $`\square`$
