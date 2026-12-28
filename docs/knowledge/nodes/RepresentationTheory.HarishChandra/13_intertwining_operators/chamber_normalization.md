---
id: unitary_shimura.chamber_normalization
title: A coherent normalization on the parabolics with fixed Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_intervals
- unitary_shimura.adjacent_pullback
- harish_chandra.coherent_specialization
- harish_chandra.induced_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.ChamberNormalization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.chamber_normalization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A coherent normalization on the parabolics with fixed Levi

**Theorem.** Let the parabolics with a given Levi be indexed by the chambers of a finite real hyperplane arrangement as in [[node:unitary_shimura.chamber_intervals|the interval proposition]]. Write $`C_i`$ for the wall sets from the initial chamber $`a`$ and $`b`$ for the opposite chamber. Consider families of pair modules with fixed rational admissible compact actions. Suppose all are irreducible on a set $`S`$ whose Zariski closure contains $`x`$.

For each adjacent step increasing the wall set, suppose there is a regular specialization inducing an injection by pullback on the prescribed ordinary eigenforms. Suppose the space of those forms at $`b`$ is nonzero. Then there are maps $`B_{ji}`$ for $`C_i\subseteq C_j`$ with the following properties.

1. Each is a nonzero regular specialization, induces an injection by pullback, and spans all regular specializations on the given interval.
2. One has $`B_{ii}=1`$ and $`B_{ki}=B_{kj}B_{ji}`$ whenever $`C_i\subseteq C_j\subseteq C_k`$.

**Proof.** The interval proposition identifies inclusion with reachability by increasing adjacent steps. Since $`C_a`$ is empty and $`C_b`$ consists of all walls, apply [[node:harish_chandra.coherent_specialization|simultaneous scalar normalization]]. $`\square`$
