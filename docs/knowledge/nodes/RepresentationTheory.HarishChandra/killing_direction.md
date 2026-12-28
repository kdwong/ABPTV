---
id: harish_chandra.killing_direction
title: The Killing functional of a Levi grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_semisimple
- harish_chandra.regular_direction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingDirection
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.parameter
  - Langlands.HarishChandra.Parabolic.Opposite.killing_direction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Killing functional of a Levi grading

**Lemma.** Let $`P,\bar P`$ be opposite with grading $`a`$ and Levi
$`\mathfrak l`$. Every functional $`\eta`$ of the form $`\kappa(b,-)`$
for $`[b,a]=0`$ vanishes on both radicals. Here $`\kappa`$ denotes
the Killing form of $`\mathfrak g`$. If $`\mathfrak g`$ is reductive,
the coadjoint stabilizer algebra of $`\kappa(a,-)`$ is precisely
$`\mathfrak l`$. Thus if it vanishes on the compact algebra, it
gives a regular direction for any affine line of inducing parameters
with the indicated slope on $`\mathfrak l`$.

**Proof.** Invariance gives $`\eta([a,Y])=0`$. Each vector of
nonzero degree is a multiple of such a bracket. If $`Y`$ stabilizes
$`\kappa(a,-)`$ then $`[a,Y]`$ is in the radical of the Killing
form, which is central. Thus $`(\mathrm{ad}a)^2Y=0`$.
Semisimplicity gives $`[a,Y]=0`$, hence $`Y\in\mathfrak l`$. The
converse follows by invariance. $`\square`$
