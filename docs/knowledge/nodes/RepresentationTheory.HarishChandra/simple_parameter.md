---
id: harish_chandra.simple_parameter
title: Intertwining at a simple parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.admissible_commutant
- harish_chandra.finite_multiplicity
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SimpleParameter
  declarations:
  - Langlands.HarishChandra.bijective_of_injective_compact
  - Langlands.HarishChandra.bijective_at_simple
  - Langlands.HarishChandra.scalar_endomorphism
  - Langlands.HarishChandra.reverse_scalar
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Intertwining at a simple parameter

**Lemma.** Let $`V`$ carry a rational admissible action of a reductive
group $`K`$. Every injective $`K`$-endomorphism $`A`$ is bijective.

**Proof.** Given $`v\in V`$, take a finite dimensional $`K`$-submodule $`U`$
containing $`v`$. Composition by $`A`$ on $`\mathrm{Hom}_K(U,V)`$ is
injective, hence surjective by
[[node:harish_chandra.finite_multiplicity|finite multiplicity]].
The inclusion $`U\to V`$ is therefore of the form $`A B`$. $`\square`$

**Proposition.** For two simultaneous actions on the same $`V`$ with
the same compact action as above, suppose the first is simple. Every
nonzero simultaneous intertwiner from the first to the second is an
isomorphism. Every endomorphism of the first is a scalar. Consequently
the composite of any nonzero intertwiner and any nonzero reverse
intertwiner, in either order, is the same nonzero scalar times the
identity.

**Proof.** The first assertion follows by simplicity and the lemma.
For an endomorphism $`T`$, choose a nonzero finite dimensional
$`K`$-submodule $`U`$. Composition by $`T`$ on $`\mathrm{Hom}_K(U,V)`$
has a nonzero eigenvector $`B`$ with eigenvalue $`a`$. The kernel of
$`T-a`$ contains the image of $`B`$, so is all of $`V`$ by simplicity.
Apply this to the composite on the first module. Since the forward
map is bijective, the scalar is nonzero and conjugation gives the
assertion on the second module. $`\square`$
