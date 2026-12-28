---
id: harish_chandra.regular_direction
title: Regular directions for two parabolics with common Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularDirection
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.radicalMap
  - Langlands.HarishChandra.Parabolic.Splitting.radical_finite
  - Langlands.HarishChandra.Parabolic.Splitting.compact_part
  - Langlands.HarishChandra.Parabolic.IsRegularDirection
  - Langlands.HarishChandra.Parabolic.IsRegularDirection.bracket
  - Langlands.HarishChandra.Parabolic.IsRegularDirection.radical
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular directions for two parabolics with common Levi

Write $`A,B`$ for parabolic splittings with the same Levi algebra and
write $`j_-`$ for the inclusion of the kernel of the second Levi
projection. Let $`\nu_z`$ be a line of characters of the Levi.

**Definition.** A regular direction is a linear form $`\eta`$ on
$`\mathfrak g`$ vanishing on $`\mathfrak k`$ and restricting to
$`\nu_1-\nu_0`$ through each Levi projection, such that every $`Y`$
with $`\eta([Y,\mathfrak g])=0`$ belongs to the Levi.

**Lemma.** The second radical is finite dimensional. There exists
a linear map $`c:\mathfrak g\to\mathfrak k`$ with
$`X-c(X)\in\mathfrak p`$ for all $`X`$. The direction vanishes on
the second radical and on all brackets within either parabolic.

**Proof.** The radical embeds in the ambient algebra. Take a linear
section of the sum map of the first parabolic and $`\mathfrak k`$
and project onto the second factor. The vanishing assertions
follow from the character restrictions. $`\square`$
