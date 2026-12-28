---
id: unitary_shimura.inverse_commutator
title: The grading on a localization at one root vector
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_half_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.InverseCommutator
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.commutator_mul
  - Langlands.RealCoveringGroups.Bruhat.commutator_pow
  - Langlands.RealCoveringGroups.Bruhat.commutator_inverse
  - Langlands.RealCoveringGroups.Bruhat.commutator_inverse_power
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The grading on a localization at one root vector

**Lemma.** Let $`R`$ be an associative unital complex algebra and $`h\in R`$. For $`u,v\in R`$ with $`[h,u]=a u`$, $`[h,v]=b v`$, one has $`[h,uv]=(a+b)uv`$. For $`n\ge0`$, $`[h,u^n]=n a u^n`$. If $`u`$ is a unit, then $`[h,u^{-1}]=-a u^{-1}`$ and $`[h,u^{-n}]=-n a u^{-n}`$.

**Proof.** The commutator with $`h`$ is a derivation. This proves the product formula and its consequence for positive powers by induction, beginning with $`[h,1]=0`$. Apply the derivation to $`uu^{-1}=1`$ and multiply on the left by $`u^{-1}`$. The power formula applied to $`u^{-1}`$ proves the last assertion. $`\square`$
