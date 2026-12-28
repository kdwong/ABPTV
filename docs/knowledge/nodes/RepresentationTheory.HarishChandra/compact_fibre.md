---
id: harish_chandra.compact_fibre
title: Irreducibility on the fibre and generation of compact sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_generation
- harish_chandra.pair_category
- harish_chandra.regular_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactFibre
  declarations:
  - Langlands.HarishChandra.Parabolic.full_of_fibre
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Irreducibility on the fibre and generation of compact sections

**Proposition.** In a compact realization with irreducible inducing
module $`E`$, let $`W`$ be a nonzero compact submodule stable under
multiplication by all left $`H`$-invariant regular functions on $`K`$.
Suppose its image by evaluation $`q`$ at the identity is stable
under the infinitesimal Levi action. Then $`W`$ is the full space.

**Proof.** The image $`qW`$ is stable under $`H`$ by equivariance.
It is nonzero by separation under translations, hence equals $`E`$
by irreducibility. Complete reducibility of the restricted compact
action permits application of [[node:harish_chandra.compact_generation]].
$`\square`$
