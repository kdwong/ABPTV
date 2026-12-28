---
id: harish_chandra.system_limits
title: Identification with a compatible continuous normalization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compare_limit
- harish_chandra.system_scalars
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemLimits
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.compare_continuous
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Identification with a compatible continuous normalization

**Theorem.** Let $`D`$ be a normalized system on a set of chambers with initial chamber $`P`$, with generic simplicity along $`u`$ and common admissible rational compact action for a reductive group. Let $`B(R,Q)`$ be the coefficientwise limits of intertwining families on $`x+tu`$ near $`t=0`$ for increasing pairs. Suppose $`B(Q,P)\ne0`$ and $`B(R,Q)B(Q,P)=B(R,P)`$ for every increasing pair. Then $`B`$ is a normalized system and $`B(R,Q)=(c_R/c_Q)D(R,Q)`$ for nonzero $`c_Q`$ with $`c_P=1`$.

**Proof.** By comparison of limits each $`B(R,Q)`$ belongs to the regular line spanned by $`D(R,Q)`$. Apply the comparison theorem for scalar normalizations. $`\square`$
