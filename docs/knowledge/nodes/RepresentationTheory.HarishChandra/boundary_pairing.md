---
id: harish_chandra.boundary_pairing
title: Comparison at a singular grading by minimal Jacquet pairings
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_perturbation
- harish_chandra.graded_pairing
- harish_chandra.boundary_exponent
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundaryPairing
  declarations:
  - Langlands.HarishChandra.Jacquet.boundary_pairing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Comparison at a singular grading by minimal Jacquet pairings

**Proposition.** Suppose $`b,d`$ are positive perturbations of the gradings $`a,c`$ for two sets of nilradical generators $`M,N`$ acting on $`V,W`$. Suppose $`V/MV`$ and $`W/NW`$ are finite dimensional. Assume for every $`t>0`$ a graded pairing between the locally finite completions for $`a+tb,c+td`$. If $`\chi`$ is an ordinary weight of $`a`$ on $`V/MV`$, then $`c`$ on $`W/NW`$ has an ordinary weight in $`\chi-\mathbb R_{\ge0}`$.

**Proof.** The positive perturbations act on the two finite dimensional quotients, so each satisfies a polynomial there. The graded pairing gives the ordinary lower ray comparison for every $`t>0`$. Apply the comparison on a face to these two commuting families. $`\square`$
