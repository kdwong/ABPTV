---
id: harish_chandra.relative_centralizers
title: Centralizers on open faces of the arrangement
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_eigenspaces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeCentralizers
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.centralizes
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.centralizer_iff
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.positive_mono
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.positive_eq
---

# Centralizers on open faces of the arrangement

**Proposition.** Assume that the relative weights of $`D`$
lie on the lines of the $`\gamma_i`$. If every form vanishing at
$`x`$ vanishes at $`y`$, then
$`\mathfrak z_{\mathfrak g}(D(x))\subseteq \mathfrak z_{\mathfrak g}(D(y))`$. Equality holds for equal
sets of vanishing indices. If for each $`i`$ one has
$`\gamma_i(x)=0`$ or $`\gamma_i(x)\gamma_i(y)>0`$, then
$`\mathfrak n(D(x))\subseteq\mathfrak n(D(y))`$.
In particular equality holds when all products are positive.

**Proof.** By selection of simultaneous weights it suffices
to consider a weight $`\lambda=0`$ or $`\lambda=c\gamma_i`$
with $`c\ne0`$. Vanishing of $`\lambda(x)`$ implies vanishing of
$`\lambda(y)`$ under the first condition. Under the second condition,
$`\lambda(x)>0`$ implies
$`\lambda(x)\lambda(y)=c^2\gamma_i(x)\gamma_i(y)>0`$.
This gives both inclusions, and the equalities follow by
interchanging the arguments. $`\square`$
