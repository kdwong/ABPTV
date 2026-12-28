---
id: unitary_shimura.count_root_rays
title: The contribution of one restricted root ray
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_perturbation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CountRootRays
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.count_root_rays
---

# The contribution of one restricted root ray

**Lemma.** Let $`\Phi`$ be a reduced restricted root system, with base $`\Delta`$ and positive system $`\Phi^+`$. Let $`(\alpha_i,c_i)_{i\in I}`$ be a finite family in $`\Phi^+\times\mathbb R_{>0}`$, and let $`D`$ be a finite set of positive reals containing all the $`c_i`$. For every $`\beta\in\Phi^+`$,

$$
\sum_{i:\alpha_i=\beta}c_i
 =\sum_{d\in D} d\thinspace\lvert\lbrace i\in I\mid c_i\alpha_i=d\beta\rbrace\rvert.
$$

**Proof.** Fix a linear functional positive on $`\Delta`$. It is positive on every positive root. If $`c_i\alpha_i=d\beta`$, reducedness implies $`\alpha_i=\pm\beta`$. Positivity excludes the minus sign, and $`\beta\ne0`$ gives $`c_i=d`$. Conversely these equalities imply $`c_i\alpha_i=d\beta`$. Interchanging the two finite sums gives the formula. $`\square`$
