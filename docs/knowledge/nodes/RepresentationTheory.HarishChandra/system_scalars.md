---
id: harish_chandra.system_scalars
title: Comparison of scalar normalizations from the initial chamber
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.standard_system
- harish_chandra.system_rescaling
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemScalars
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.scalars
  - Langlands.HarishChandra.IsStandardSystem.prescribe
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Comparison of scalar normalizations from the initial chamber

**Proposition.** Let $`D`$ be a normalized system on a chamber set with initial chamber $`P`$. Suppose maps $`B(R,Q)`$ belong to the regular lines on increasing intervals, $`B(Q,P)`$ is nonzero for every $`Q`$, and $`B(R,Q)B(Q,P)=B(R,P)`$ for every $`Q\preceq R`$. Then there exist nonzero constants $`c_Q`$, with $`c_P=1`$, such that $`B(R,Q)=(c_R/c_Q)D(R,Q)`$ on all increasing intervals. Consequently $`B`$ is a normalized system.

**Proof.** Write $`B(Q,P)=c_QD(Q,P)`$. Composition at $`P`$ gives $`c_P=1`$. If $`B(R,Q)=aD(R,Q)`$, composition with $`B(Q,P)`$ gives $`a c_Q=c_R`$ by nonvanishing of $`D(R,P)`$. The ratio formula proves nonvanishing and the product identities. Rescaling the given rational system by these ratios gives the assertion. $`\square`$
