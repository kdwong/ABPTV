---
id: unitary_shimura.orthogonal_one_factor_spherical_multiplicity
title: Spherical Weyl multiplicity when one orthogonal factor acts trivially
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_spherical_petite_realization
- unitary_shimura.orthogonal_type_a_normalizer_projection
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactSphericalClassification
  declarations:
  - Langlands.RealCoveringGroups.orthogonalProductSphericalMultiplicity_classEquiv_of_trivial_positive
  - Langlands.RealCoveringGroups.typeD_sphericalMultiplicity_classEquiv_of_trivial_negative
verification:
  alignment: pending
---

# Spherical Weyl multiplicity when one orthogonal factor acts trivially

Let $`J`$ be a nonempty finite set of $`n`$ shared coordinates, and let the
positive coordinate set be $`T=J\sqcup U`$. Let $`N`$ be the stabilizer of the
split diagonal directions in $`\mathrm{SO}(T)\times\mathrm{SO}(J)`$
and $`M`$ the kernel of its signed coordinate action. The permutation
component of that action gives the unsigned homomorphism $`N/M\to S_J`$.

**Proposition.** Let $`E`$ and $`F`$ be irreducible representations of the
positive and negative factors. Suppose $`E`$ has trivial action, and suppose
$`F`$ is smooth in the Cayley atlas and has level at most two on one
coordinate-plane rotation. If $`\mathrm{Hom}_M(E\otimes F,\mathbb C)`$
is nonzero, it is irreducible as a representation of $`N/M`$. Its action is
trivial or equivalent to the inflation along $`N/M\to S_J`$ of the
[[node:unitary_shimura.exterior_tensor_orbit_spherical|deletion kernel]]
in a degree $`r`$ with $`1\le r`$ and $`2r\le n`$. If $`T=J`$, the same
conclusion holds when $`F`$ has trivial action and $`E`$ satisfies the
smoothness and level hypotheses.

**Proof.** If the positive action is trivial, projection to the negative
factor identifies the spherical multiplicity with the pullback of the
type $`A`$ spherical multiplicity of $`F`$. In equal dimension, exchange of
the factors preserves the signed Weyl action, so the same comparison
applies to $`E`$ when the negative action is trivial. The type $`A`$
reference-plane theorem identifies the nonzero multiplicity with the
trivial representation or a two-row deletion representation. The
homomorphism of Weyl quotients is surjective and its permutation action
is the unsigned action. Pullback therefore preserves irreducibility
and gives the stated labels. $`\square`$
