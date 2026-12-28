---
id: harish_chandra.central_action
title: Inflation with a scalar character
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralAction
  declarations:
  - Langlands.HarishChandra.centralAction
  - Langlands.HarishChandra.centralHom
  - Langlands.HarishChandra.descendHom
  - Langlands.HarishChandra.descendSubmodule
  - Langlands.HarishChandra.central_lie
  - Langlands.HarishChandra.descend_lie
  - Langlands.HarishChandra.central_simple
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Inflation with a scalar character

**Definition.** Let $`r:\mathfrak g_1\to\mathfrak g`$ be a Lie
algebra homomorphism and $`\lambda`$ a character of $`\mathfrak g_1`$.
Inflate an action $`\sigma`$ by $`r`$ and add $`\lambda`$ times the
identity. The new action on $`X`$ is $`\sigma(rX)+\lambda(X)1`$.
Leave the compact group action unchanged. Inflation of a morphism,
descent of a morphism and descent of a stable subspace preserve
the underlying linear map and vector subspace respectively.

**Proposition.** Every intertwiner remains an intertwiner under
the same inflation on both sides. For surjective $`r`$ every
intertwiner and stable subspace descends. In particular simple
modules remain simple.

**Proof.** Scalar operators commute with every linear map and
$`\lambda`$ annihilates brackets. A map intertwining both enlarged
actions therefore intertwines the actions of $`rX`$ by cancellation
of the equal scalar terms. For a stable subspace subtract
$`\lambda(X)v`$ from the new action on $`v`$. Every $`Y\in\mathfrak g`$
is $`rX`$ for some $`X`$, giving both assertions. $`\square`$
