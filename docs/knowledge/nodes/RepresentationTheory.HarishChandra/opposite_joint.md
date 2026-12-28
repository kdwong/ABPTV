---
id: harish_chandra.opposite_joint
title: Lifting one ordinary exponent to commuting split directions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.opposite_frame
- harish_chandra.common_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.OppositeFrame
  declarations:
  - Langlands.HarishChandra.Jacquet.OppositeFrame.joint_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Lifting one ordinary exponent to commuting split directions

**Lemma.** Suppose the regular grading data hold and $`V/NV`$ is finite dimensional. If $`\chi`$ occurs for $`a`$ on the ordinary quotient, it occurs for a nonzero form which is simultaneously an eigenform of all $`H_i`$.

**Proof.** The span of $`NV`$ is stable under $`a`$ and every $`H_i`$ by the normalizer conditions. The operators commute. Take a simultaneous eigenvector in the $`\chi`$-eigenspace for precomposition by $`a`$ in $`(V/NV)^*`$. $`\square`$
