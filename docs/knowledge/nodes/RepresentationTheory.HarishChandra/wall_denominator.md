---
id: harish_chandra.wall_denominator
title: Cancellation of denominators in one wall coordinate
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.preserves_divisibility
- harish_chandra.hyperplane_divisor
- harish_chandra.line_pullback
- harish_chandra.spectral_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallDenominator
  declarations:
  - Langlands.HarishChandra.wall_linear
  - Langlands.HarishChandra.wall_denominator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Cancellation of denominators in one wall coordinate

**Lemma.** Let $`L(w)=1`$ and suppose that $`p`$ is nonzero somewhere on the affine hyperplane $`L=L(x)`$. Every nonzero polynomial in the single coordinate $`L`$ preserves divisibility by $`p`$ at $`x`$.

**Proof.** Put $`d=L-L(x)`$. If $`df=pg`$, then $`g`$ vanishes on the hyperplane by the preceding lemma. Hence $`g=dq`$ and cancellation gives $`f=pq`$. Every nonzero polynomial in $`L`$ is a power of $`d`$ times a polynomial nonzero at $`x`$, by taking the multiplicity at $`L(x)`$. Both factors can be cancelled. $`\square`$
