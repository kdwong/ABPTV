---
id: unitary_shimura.restricted_interior
title: A point of the open restricted chamber
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedInterior
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.restricted_interior
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A point of the open restricted chamber

**Lemma.** For a base of a finite root system in $`U`$ there exists
$`y\in U^*`$ such that $`y(\alpha_i)>0`$ for every simple root.

**Proof.** The simple roots form a basis. Assign the value one
on each basis vector and extend by linearity. $`\square`$
