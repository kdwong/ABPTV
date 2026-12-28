---
id: harish_chandra.grading_stabilizer
title: The compact stabilizer of the grading functional
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.derived_killing
- harish_chandra.osborne_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingStabilizer
  declarations:
  - Langlands.HarishChandra.Osborne.semisimple_image
  - Langlands.HarishChandra.Osborne.killing_stabilizer
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compact stabilizer of the grading functional

**Lemma.** Let $`\mathfrak g`$ be finite-dimensional reductive over
$`\mathbb C`$ and let $`a`$ be in the image of a finite-dimensional
semisimple Lie algebra under a Lie homomorphism to $`\mathfrak g`$.
Then $`a`$ belongs to $`[\mathfrak g,\mathfrak g]`$. For every
$`k\in K`$, the functional $`\kappa(a,-)`$ is fixed by $`k`$ if and
only if $`\mathrm{Ad}(k)a=a`$.

**Proof.** A semisimple Lie algebra is the span of its brackets.
Their images lie in the derived ideal. Since that ideal is stable
under $`K`$ and the Killing form is invariant, the difference
$`\mathrm{Ad}(k^{-1})a-a`$ belongs to the derived ideal and
is orthogonal to all of $`\mathfrak g`$ if the functional is fixed.
Nondegeneracy on the derived ideal gives the assertion. The
converse follows directly from invariance. $`\square`$
