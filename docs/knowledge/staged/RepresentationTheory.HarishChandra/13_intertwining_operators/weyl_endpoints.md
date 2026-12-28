---
id: unitary_shimura.weyl_endpoints
title: Weyl products in two given end realizations
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_products
- harish_chandra.intertwiner_transport
- harish_chandra.standard_system
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylEndpoints
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_endpoints
---

# Weyl products in two given end realizations

**Lemma.** Let $`(F_{ij})`$ be a standard intertwining system in
a common compact realization. Let $`\alpha,\beta`$ be isomorphisms
from the two compact end modules $`s,t`$ onto given modules $`I,O`$.
Suppose $`\beta F_{st}\alpha^{-1}=T`$. Along an admissible
length-additive Weyl factorization with successive chambers
$`Q_0,\ldots,Q_n`$, the product in the compact realization equals
$`F_{Q_0,Q_n}`$. When $`Q_0=s`$ and $`Q_n=t`$, for each vector $`v`$
in the compact realization one has

$$
\beta F_{Q_{n-1},Q_n}\cdots F_{Q_0,Q_1}v=T\alpha v,
$$

where an empty product is the identity.

**Proof.** Apply the Weyl product theorem to the identity and
composition laws of the standard system. Substitute the two end
chambers and evaluate $`\beta F_{st}\alpha^{-1}=T`$ at $`\alpha v`$.
$`\square`$
