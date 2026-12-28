---
id: harish_chandra.closure_group
title: The affine group of a closed subgroup of complex points
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.convolution_points
- reductive_groups.rational_subgroup_closure
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ClosureGroup
  declarations:
  - Langlands.HarishChandra.closureGroup
---

# The affine group of a closed subgroup of complex points

**Definition.** Let $`A`$ be a finitely generated commutative complex
Hopf algebra and $`S`$ a subgroup of its group of complex points. The
algebraic closure of $`S`$ has coordinate algebra $`A/I(S)`$, where
$`I(S)`$ is the ideal of functions vanishing on $`S`$. Its points
are all algebra maps $`A/I(S)\to\mathbb C`$, with the convolution
product.

**Verification.** The vanishing ideal is a Hopf ideal by the theorem
on rational subgroup closure. The quotient is finitely generated.
Two classes having equal values at all complex points have equal
values at every element of $`S`$, so their difference vanishes in
the quotient. The counit and comultiplication identities follow
from the convolution formula. $`\square`$
