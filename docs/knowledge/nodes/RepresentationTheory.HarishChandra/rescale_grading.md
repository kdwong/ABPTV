---
id: harish_chandra.rescale_grading
title: Positive rescaling and the value of the grading line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
- harish_chandra.grading_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.RescaleGrading
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.smul
  - Langlands.HarishChandra.Parabolic.IsGradingLine.value
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Positive rescaling and the value of the grading line

**Lemma.** If $`B,B'`$ are opposite with grading $`b`$, they are
opposite with grading $`rb`$ for every real $`r>0`$. If $`\mu`$ is a
grading line for the Levi embedding $`n`$ and the grading $`b`$, then

$$
 \mu_t(X)=\mu_0(X)+t\kappa_{\mathfrak l}(nb,nX).
$$

**Proof.** Rescaling preserves centrality and compact fixedness and
multiplies every grading eigenvalue by $`r`$, preserving both signs.
The second assertion follows from the affine equation, since a
complex linear form on $`\mathbb C`$ is multiplication by its value
at one. $`\square`$
