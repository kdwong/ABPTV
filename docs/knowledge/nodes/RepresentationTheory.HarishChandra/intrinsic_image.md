---
id: harish_chandra.intrinsic_image
title: The intrinsic simple quotient and opposite socle
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.head_range
- harish_chandra.monoform_socle
- harish_chandra.proper_maps
- harish_chandra.long_comparison
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.IntrinsicImage
  declarations:
  - Langlands.HarishChandra.GK.harish_chandra_submodule
  - Langlands.HarishChandra.GK.intrinsic_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The intrinsic simple quotient and opposite socle

**Theorem.** Every simultaneous submodule of a Harish-Chandra module
is Harish-Chandra. Let $`X,Y`$ be algebraic pair modules with $`Y`$
Harish-Chandra and monoform. Suppose
$`\mathrm{Hom}(C,Y)=0`$ for every proper submodule $`C`$ of $`X`$.
Then for each nonzero homomorphism $`T:X\to Y`$ one has

$$
 \ker T=\mathrm{rad}X,\qquad \mathrm{im}T=\mathrm{soc}Y.
$$

The head and the opposite socle are irreducible, and $`T`$ induces the
unique isomorphism of the two compatible with the given projection and
inclusion. Every homomorphism $`X\to Y`$ has the form $`cT`$ for a unique
$`c\in\mathbb C`$.

**Proof.** The first assertion follows from closure under subobjects.
Vanishing implies that the kernel of $`T`$ is the greatest proper
submodule and that the simple image is a quotient of no proper
submodule. By monoformness that image is least nonzero. Apply the
two extremal identifications and the head isomorphism. Finally the
image is Harish-Chandra by the first assertion. Scalar uniqueness
follows from Schur's lemma and multiplicity one as in the scalar
comparison for a long operator. $`\square`$
