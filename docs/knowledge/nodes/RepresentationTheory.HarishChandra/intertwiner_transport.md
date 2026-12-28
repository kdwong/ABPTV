---
id: harish_chandra.intertwiner_transport
title: Change of realization and scalar normalization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.simple_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.IntertwinerTransport
  declarations:
  - Langlands.HarishChandra.transport_apply
  - Langlands.HarishChandra.transport_id
  - Langlands.HarishChandra.transport
  - Langlands.HarishChandra.transport_comp
  - Langlands.HarishChandra.transport_range
  - Langlands.HarishChandra.transport_greatest
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Change of realization and scalar normalization

**Definition.** For a homomorphism of representations $`T\colon V\to W`$,
isomorphisms $`a\colon V\to V'`$, $`b\colon W\to W'`$ and $`c\in\mathbb C`$,
the transported operator with scalar $`c`$ is $`c\thinspace bTa^{-1}`$.

**Proposition.** Under composition the intermediate isomorphisms cancel
and the scalars multiply. For $`c\ne0`$ the range is $`b(\mathrm{im}T)`$.
If $`\ker T`$ is the greatest proper submodule of $`V`$, the transported
operator has greatest proper kernel in $`V'`$ and has simple image.

**Proof.** The composition identity follows from $`b^{-1}b=1`$ and
linearity. Every value $`c\thinspace bT(a^{-1}x)`$ is $`bT(ca^{-1}x)`$ and $`bT(v)`$ is
the value at $`a(c^{-1}v)`$. The kernel is $`a(\ker T)`$ since $`b`$ is
injective and $`c\ne0`$. This kernel is proper since $`a`$ is bijective.
For any proper submodule of $`V'`$ the inverse image under $`a`$ is a proper
submodule of $`V`$, hence is contained in $`\ker T`$. The simple image
assertion follows from [[node:harish_chandra.simple_image|the image theorem]].
$`\square`$
