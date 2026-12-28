---
id: root_data.strong_orthogonality
title: Strong orthogonality of roots
kind: definition
status: formalized
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
uses:
- root_data.root_systems
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.RootData.StrongOrthogonality
  declarations:
  - RootPairing.IsStronglyOrthogonal
  - Langlands.RootData.stronglyOrthogonal_symm
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Strong orthogonality of roots

**Definition.** Let $`P`$ be a root pairing over a commutative ring, with roots
$`\alpha_i`$ indexed by a set $`I`$. Two indices $`i,j\in I`$ are **strongly
orthogonal** if $`i\ne j`$, $`\alpha_i\ne-\alpha_j`$, and neither
$`\alpha_i+\alpha_j`$ nor $`\alpha_i-\alpha_j`$ belongs to the set of roots.

**Lemma.** For a root pairing over $`\mathbb R`$, strong orthogonality is symmetric.

**Proof.** The distinctness condition is symmetric. The equality
$`\alpha_j=-\alpha_i`$ is equivalent to $`\alpha_i=-\alpha_j`$, and addition is
commutative. The set of roots is closed under negation, so
$`\alpha_j-\alpha_i`$ is a root if and only if $`\alpha_i-\alpha_j`$ is a root.
Thus every condition is preserved when $`i`$ and $`j`$ are interchanged. $`\square`$
