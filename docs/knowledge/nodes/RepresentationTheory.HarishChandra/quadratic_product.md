---
id: harish_chandra.quadratic_product
title: Products of quadratic factors in one endomorphism
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.casimir_sublevel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.QuadraticProduct
  declarations:
  - Langlands.HarishChandra.Casimir.quadraticProduct
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Products of quadratic factors in one endomorphism

**Definition.** If $`T`$ is an endomorphism over an extension field of $`\mathbb R`$ and $`L`$ is a finite list of real numbers, set $`Q_L(T)=\prod_{r\in L}(T^2+r\thinspace1)`$, with the empty product equal to the identity.
