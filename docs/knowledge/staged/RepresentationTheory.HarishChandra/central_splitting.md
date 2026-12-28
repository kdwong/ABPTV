---
id: harish_chandra.central_splitting
title: A split central summand of an algebraic pair
kind: definition
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralSplitting
  declarations:
  - Langlands.HarishChandra.IsCentralSplitting
  - Langlands.HarishChandra.centralPart
---

# A split central summand of an algebraic pair

**Definition.** Let $`r:\mathfrak g_1\to\mathfrak g`$ be a projection of algebraic pairs with the same compact group and with central kernel fixed pointwise by the compact group. A central splitting is a $`K`$-equivariant Lie homomorphism $`j:\mathfrak g\to\mathfrak g_1`$ preserving the compact embedding and satisfying $`rj=1`$. Its central projection as a linear map is

$$
 \epsilon(X)=X-jrX.
$$
