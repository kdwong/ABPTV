---
id: harish_chandra.wall_pointwise
title: The central wall directions under the compact group
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_direction
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallPointwise
  declarations:
  - Langlands.HarishChandra.Parabolic.WallDirection.fixed_of_abelianization
---

# The central wall directions under the compact group

**Lemma.** Let $`b`$ be a transverse direction at the relative wall
with equation $`\alpha`$, and put $`d=nb`$. If the compact group
of $`L`$ acts trivially on $`\mathfrak l/[\mathfrak l,\mathfrak l]`$
and $`\mathfrak l`$ is reductive, it fixes
$`nD(z)-\alpha(z)d`$ for every $`z`$.

**Proof.** This element is central by transversality.
The compact translate of a central element is central.
Their difference belongs to the derived algebra by hypothesis.
The centre and the derived algebra intersect trivially. $`\square`$
