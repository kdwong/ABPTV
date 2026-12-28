---
id: harish_chandra.dominant_integral_height
title: Signs of integral heights on a dominant Cartan element
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_height_element
- harish_chandra.ambient_weight_root
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.DominantIntegralHeight
  declarations:
  - Langlands.HarishChandra.Jacquet.dominant_integral_height
---

# Signs of integral heights on a dominant Cartan element

**Lemma.** Fix a base $`B`$ of the absolute roots of a semisimple summand $`\mathfrak s`$ in $`\mathfrak g`$, with complementary summand centralizing $`\mathfrak s`$. Let $`H`$ belong to the Cartan subalgebra $`\mathfrak t`$ of $`\mathfrak s`$, and assume $`\mathrm{Re}\alpha(H)\geq0`$ for every $`\alpha\in B`$. There exists $`\Lambda\in\mathfrak t`$ such that for each simultaneous weight $`\beta`$ on $`\mathfrak g`$ with $`\mathrm{Re}\beta(H)\ne 0`$, the value $`\beta(\Lambda)`$ is an integer of the same sign as $`\mathrm{Re}\beta(H)`$.

**Proof.** Take the Cartan element representing height relative to $`B`$. By the preceding lemma $`\beta`$ is an absolute root. A positive root is a nonnegative integer combination of the simple roots, hence has nonnegative real part at $`H`$. The opposite assertion holds for negative roots. Nonvanishing of the real part determines the sign of the root and therefore the sign of its height. $`\square`$
