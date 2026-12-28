---
id: unitary_shimura.split_transport
title: Weyl transport of split evaluations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_variables
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitVariables
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.splitPull_one
  - Langlands.RealCoveringGroups.StandardIntegral.splitPull_mul
  - Langlands.RealCoveringGroups.StandardIntegral.splitValue_pull
  - Langlands.RealCoveringGroups.StandardIntegral.splitValue_real
  - Langlands.RealCoveringGroups.StandardIntegral.splitValue_separates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Weyl transport of split evaluations

**Lemma.** For the complexified split directions $`y`$ one has $`y1=y`$, $`(yw)v=y(wv)`$ and $`\langle yw,\lambda\rangle=\langle y,w\lambda\rangle`$. The real directions have their ordinary real values, and these separate vectors of $`X`$.

**Proof.** The first identities follow by composition of linear maps. Apply a real linear form nonzero on the difference of two distinct vectors to prove separation. $`\square`$
