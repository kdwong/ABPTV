---
id: unitary_shimura.gallery_integral
title: Existence and uniqueness from the adjacent integrals for any parabolic
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.minimal_galleries
- unitary_shimura.rank_one_construction
- unitary_shimura.induced_integral
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Integrals.GalleryIntegral
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.gallery_integral
  - Langlands.RealCoveringGroups.StandardIntegral.of_adjacent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Existence and uniqueness from the adjacent integrals for any parabolic

**Theorem.** Fix a finite real hyperplane arrangement with chambers
indexed as in [[node:unitary_shimura.minimal_galleries|existence of
minimal galleries]]. For each chamber $`P`$ let $`V_P`$ be a module with
an injective scalar section realization $`F_P`$. Fix the initial chamber
$`P_0`$, and write $`S(P)`$ for the separating hyperplanes. For each pair
$`P,Q`$ let $`\mu_{Q|P}`$ be a countable sum of finite measures on the ambient group,
with $`\mu_{P_0|P_0}`$ the unit point mass. Assume the following conditions.

1. For each adjacent step $`P\to Q`$ adding one hyperplane there is a
   morphism realizing the standard integral with measure $`\mu_{Q|P}`$.
2. The image of $`\mu_{Q|P}\times\mu_{P|P_0}`$ by $`(y,x)\mapsto xy`$
   equals $`\mu_{Q|P_0}`$ for each such step.
3. For every $`Q`$ the direct integrals from $`P_0`$ to $`Q`$ converge
   absolutely on all the given scalar sections and their translates.

There exists a unique morphism realizing the direct integral to every
$`Q`$. For any choice of the adjacent operators, their product along any
minimal gallery starting at $`P_0`$ realizes the direct integral to its
endpoint.

**Proof.** The [[node:unitary_shimura.rank_one_construction|iterated
integral formula]] applies since all the steps of a minimal gallery
increase the set of separating hyperplanes by one. A minimal gallery
exists by the hyperplane lemma. The two assertions now follow from
the integral formula and injectivity of the target realization.
$`\square`$

In the setting of ordinary induction the adjacent integrals can be
obtained by [[node:unitary_shimura.induced_integral|induction from a
Levi subgroup]].
