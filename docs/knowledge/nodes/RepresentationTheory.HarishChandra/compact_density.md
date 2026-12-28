---
id: harish_chandra.compact_density
title: Uniform density of the restricted coordinate algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_growth
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDensity
  declarations:
  - Langlands.HarishChandra.Jacquet.compact_density
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform density of the restricted coordinate algebra

**Proposition.** Let $`r:\mathcal A\to C(L,\mathbb C)`$ be a homomorphism of unital complex algebras, where $`L`$ is compact Hausdorff. If its image is stable under complex conjugation and separates points, every continuous function on $`L`$ is uniformly approximable by $`r(\mathcal A)`$.

**Proof.** Apply the complex Stone–Weierstrass theorem to the image, viewed as a self-adjoint subalgebra of $`C(L,\mathbb C)`$. $`\square`$
