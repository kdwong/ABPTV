---
id: unitary_shimura.split_radicals
title: The split centralizer and the two minimal radicals
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_iwasawa
- unitary_shimura.split_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitRadicals
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.split_radicals_of_expansion
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.split_radicals
---

# The split centralizer and the two minimal radicals

**Lemma.** For the restricted Iwasawa decomposition of the ambient
algebra the two minimal radicals and the centralizer of the real
split Cartan span $`\mathfrak g`$ over $`\mathbb C`$. Only the weight equations, the description of the opposite radical by the nonzero weights, the duality of the $`r_j`$ on the $`X_i`$, and the Iwasawa expansion are required.

**Proof.** Let $`T`$ be their sum. In the restricted coordinates,
all $`X_j`$ belong to $`T`$ by the weight equations. For each $`Y`$ the
vector $`Y+\sum_j r_j(Y)Z_j`$ is in $`T`$ by the Iwasawa expansion,
since each split direction centralizes the split Cartan. Taking
$`Y=X_i`$ gives $`X_i+Z_i\in T`$, whence $`Z_i\in T`$. Substitution
proves $`Y\in T`$ for arbitrary $`Y`$. $`\square`$
