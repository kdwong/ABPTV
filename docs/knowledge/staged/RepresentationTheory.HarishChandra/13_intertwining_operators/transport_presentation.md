---
id: unitary_shimura.transport_presentation
title: Transport of the complete Cartan presentation to an opposite splitting
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_presentation
- harish_chandra.iwasawa_transport
- harish_chandra.cartan_refinement_transport
- harish_chandra.opposite_cartan_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.TransportPresentation
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.transport
---

# Transport of the complete Cartan presentation to an opposite splitting

**Proposition.** Let $`A,B`$ be opposite parabolic splittings
of grading $`a`$ with Levi embedding $`e`$, and let $`C`$ be a Cartan
presentation for $`A`$ with minimal nilradical map $`i`$ and
spanning family $`N`$ in the Levi radical. Let $`\theta`$ be a
complex Lie involution of the ambient Lie algebra fixing
$`\mathfrak k`$ pointwise, commuting with $`K`$, carrying $`e(a)`$
to $`-e(a)`$ and inducing $`\phi`$ on the Levi. Then $`B`$ admits
a Cartan presentation with minimal nilradical $`\theta i`$,
Levi family $`\phi N`$, and split map $`\phi H_0`$.

**Proof.** The restriction $`\phi`$ fixes the compact Levi Lie
algebra pointwise, by compatibility of the two compact embeddings.
By equivariance and injectivity of $`e`$, it commutes with the
compact Levi group. Apply
[[node:harish_chandra.iwasawa_transport|transport of the Iwasawa decomposition]]
in the ambient algebra and the Levi. The spans of the two
radicals are transported by the same maps. In particular
the given nilradical sum for $`A`$ becomes the corresponding
sum for $`B`$, by the positive radical transport lemma.

Retain the compact form and send all noncompact directions
through $`\theta`$. Their differences from the compact directions
are in the opposite parabolic and have Levi projections
normalizing $`\phi i_M`$ by transport of the projection graph
and of the normalizer. The abstract semisimple summand,
Cartan algebra, positive system and split coordinates in the
Cartan remain the same. Compose the embedding of the summand
with $`\theta`$. Transport the Cartan refinement, the parabolic
inclusions and the centralizer relation by $`\theta`$. Since
$`\theta`$ commutes with the compact adjoint action, the given
simple representatives and inner actions remain valid. The
remaining root conditions refer only to the abstract Cartan.
$`\square`$
