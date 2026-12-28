---
id: unitary_shimura.trivial_spherical_petite_type
title: The trivial spherical compact type
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_type_level
- unitary_shimura.petite_type_sets
- unitary_shimura.compact_component_multiplicity
- unitary_shimura.compact_multiplicity_weyl_action
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
  declarations:
  - Langlands.RealCoveringGroups.trivialComplexRepresentation_irreducible
  - Langlands.RealCoveringGroups.trivialComplexRepresentation_smooth
  - Langlands.RealCoveringGroups.trivialComplexRepresentation_level_zero
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityTrivialEquiv
  - Langlands.RealCoveringGroups.trivialWeylType_mem_sphericalPetiteWeylConstituents
verification:
  alignment: pending
---

# The trivial spherical compact type

**Proposition.** The trivial one-dimensional complex representation of
a real Lie group $`K`$ is smooth, irreducible, and of level zero relative
to every prescribed family of compact tangent vectors. For subgroups
$`A,K`$ of a group $`G`$, its spherical multiplicity for $`M=K\cap A`$ is
the trivial one-dimensional representation of $`N_K(A)/M`$.

**Proof.** Every orbit map is constant. Hence it is smooth and its
differential vanishes. Each imaginary differential is therefore zero
and has no eigenvalue other than zero. The representation is
irreducible by dimension one.

The spherical multiplicity consists of all linear maps
$`\mathbb C\to\mathbb C`$. Evaluation at one identifies this space
with $`\mathbb C`$, with inverse given by multiplication by a scalar.
In the spherical action, a representative of the normalizer acts by
precomposition with its inverse on the trivial representation, so the
action is the identity. $`\square`$

**Corollary.** For any specified family of compact tangent vectors
in a compact real Lie group $`K`$, the trivial Weyl class belongs to
the [[node:unitary_shimura.petite_type_sets|spherical petite constituent set]].

**Proof.** The trivial compact type has level at most two and contains
the trivial Cartan character. Its spherical multiplicity is the
trivial Weyl representation by the proposition. $`\square`$
