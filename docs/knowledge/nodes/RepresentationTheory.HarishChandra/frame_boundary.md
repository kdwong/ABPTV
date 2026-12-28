---
id: harish_chandra.frame_boundary
title: Opposite comparison on a parabolic face from regular gradings
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_comparison
- harish_chandra.boundary_exponent
- harish_chandra.positive_perturbation
- harish_chandra.minimal_pairings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FrameBoundary
  declarations:
  - Langlands.HarishChandra.Jacquet.frame_boundary
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite comparison on a parabolic face from regular gradings

Let $`L,R`$ span opposite minimal nilradicals. Let $`a,b`$ commute, with $`a`$ weakly positive and $`b`$ strictly positive on $`R`$, and with $`-a,-b`$ satisfying the corresponding conditions on $`L`$. Assume $`i`$ parametrizes the nilradical spanned by $`R`$, that $`V/LV`$ has finite dimension, and that $`V^\vee`$ is finitely generated over the image of $`i`$. Suppose the geometric data of the regular grading theorem are given for $`-a-tb`$ for every $`t>0`$.

**Theorem.** If $`\chi`$ occurs for $`-a`$ on $`V/LV`$, then $`\chi-r`$ occurs for $`a`$ on $`V^\vee/RV^\vee`$ for some $`r\ge0`$.

**Proof.** Both ordinary quotients are finite dimensional. Apply regular comparison at each positive perturbation. On the two quotients the commuting operators have finite simultaneous spectra. The lower ray comparison at all positive parameters therefore gives the same comparison at zero by the boundary exponent theorem. $`\square`$
