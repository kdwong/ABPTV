---
id: unitary_shimura.simple_levi_transport
title: Transport of the Levi simple roots
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.dominant_shortest
- unitary_shimura.weyl_levi_chamber
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SimpleLeviTransport
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.transports_simple_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transport of the Levi simple roots

Suppose $`wy`$ is dominant and $`w`$ inverts exactly those
positive roots with strictly negative pairing against $`y`$.
Then $`w`$ sends every simple root with zero pairing to a
simple root.

**Proof.** Let $`\alpha`$ be such a simple root. Then
$`w\alpha`$ is positive. If its coroot is not simple it is a sum
of two positive coroots. Both have zero pairing against $`wy`$
by dominance. Their inverse images are positive, since
$`w`$ preserves signs on roots pairing to zero against $`y`$.
This decomposes $`\alpha^\vee`$ into positive coroots,
contrary to simplicity. $`\square`$
