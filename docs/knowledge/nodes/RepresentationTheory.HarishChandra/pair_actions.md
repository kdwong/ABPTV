---
id: harish_chandra.pair_actions
title: The two actions of an algebraic pair module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions
  declarations:
  - Langlands.HarishChandra.GK.compact
  - Langlands.HarishChandra.GK.differential
  - Langlands.HarishChandra.GK.joint_eq
  - Langlands.HarishChandra.GK.compatible
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The two actions of an algebraic pair module

**Definition.** For a [[node:harish_chandra.pair_category|module $`X`$ for the pair]]
denote the action of $`k\in K`$ on $`X`$ by $`\pi_X(k)`$ and the action of
$`Z\in\mathfrak g`$ by $`d\pi_X(Z)`$. These are the restrictions of the
simultaneous action to the corresponding generators.

**Proposition.** The restrictions form a compatible pair of actions, and
their simultaneous action equals the given action on $`X`$.

**Proof.** The relations of a module for the pair give the group law,
the Lie algebra law and compatibility for these restrictions. The two
simultaneous actions agree on the generators, hence on their products.
$`\square`$
