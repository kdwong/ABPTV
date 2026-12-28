---
id: unitary_shimura.shortest_slope
title: Least inversion representative for a restricted slope
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.positive_parameter
- unitary_shimura.dominant_shortest
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.ShortestSlope
  declarations:
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.shortest_slope
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Least inversion representative for a restricted slope

Let $`\zeta`$ vanish on the simple Levi coroots indexed by $`J`$ and be strictly positive on the remaining simple coroots.

**Lemma.** For every $`v\in W`$ there is $`w\in W`$ with $`w\zeta=v\zeta`$ such that no inversion of $`w`$ belongs to the Levi subsystem.

**Proof.** Among all representatives carrying $`\zeta`$ to $`v\zeta`$, minimize the number of inversions. If $`w`$ inverted a positive root $`\alpha`$ of the Levi subsystem, the reflection $`s_\alpha`$ would fix $`\zeta`$. The element $`ws_\alpha`$ sends $`\alpha`$ to a positive root. Its inversion number is therefore strictly smaller than that of $`w`$, a contradiction. $`\square`$
