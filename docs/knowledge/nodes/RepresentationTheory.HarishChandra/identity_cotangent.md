---
id: harish_chandra.identity_cotangent
title: Separation of cotangent vectors by left-invariant derivations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.tangent_ideal
- linear_algebraic_groups.lie_algebra_of_algebraic_group
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.IdentityCotangent
  declarations:
  - Langlands.HarishChandra.Orbit.cotangent_separation
  - Langlands.HarishChandra.Orbit.identity_cotangent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Separation of cotangent vectors by left-invariant derivations

**Lemma.** Let $`A`$ be a complex commutative algebra with augmentation $`\epsilon`$ and $`m=\ker\epsilon`$. An element $`a\in m`$ whose value under every derivation to the residue field is zero belongs to $`m^2`$. In particular, for the coordinate ring of an affine group it suffices to test the values at the identity of all left-invariant derivations.

**Proof.** If $`a\notin m^2`$, take a functional $`f`$ on $`A`$ vanishing on $`m^2`$ with $`f(a)\ne0`$. Then $`d(x)=f(x-\epsilon(x)1)`$ is a derivation to the residue field, by expanding the product of the two centred factors. It has $`d(a)\ne0`$. For an affine group every such derivation extends by comultiplication to a left-invariant derivation. $`\square`$
