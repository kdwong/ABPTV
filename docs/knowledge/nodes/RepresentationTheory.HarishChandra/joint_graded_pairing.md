---
id: harish_chandra.joint_graded_pairing
title: A single invariant pairing for all positive perturbations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_perturbation
- harish_chandra.graded_pairing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JointGradedPairing
  declarations:
  - Langlands.HarishChandra.Jacquet.JointGradedPairing
  - Langlands.HarishChandra.Jacquet.JointGradedPairing.perturb
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A single invariant pairing for all positive perturbations

**Proposition.** Fix simultaneous nonnegative and positive gradings $`a,b`$ and $`c,d`$ on two systems of nilradical generators. Assume both first coinvariant spaces are finite dimensional. Suppose a bilinear pairing on the locally finite Jacquet spaces for $`b,d`$ is nondegenerate on the left and intertwines both $`a,c`$ and $`b,d`$. Then it gives a graded pairing for $`a+tb,c+td`$ for every $`t>0`$.

**Proof.** The Jacquet spaces are unchanged by either positive perturbation. The corresponding endomorphisms on the fixed spaces are the sums of the respective completed actions with coefficients $`1,t`$. Bilinearity and the two intertwining identities give the assertion. $`\square`$
