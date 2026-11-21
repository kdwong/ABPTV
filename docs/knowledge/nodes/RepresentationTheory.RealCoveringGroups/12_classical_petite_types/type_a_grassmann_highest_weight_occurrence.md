---
id: unitary_shimura.type_a_grassmann_highest_weight_occurrence
title: Real Grassmannian occurrence for even dominant weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_grassmann_column_weights
- unitary_shimura.compact_spherical_joint_eigenweights
- unitary_shimura.orthogonal_exterior_weights
- unitary_shimura.type_a_orthogonal_block_exterior_pairing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGrassmannHighestWeightOccurrence
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAGrassmannOccurrence_of_evenDominantWeight
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannOccurrence
  - Langlands.RealCoveringGroups.exists_typeAOddGrassmannOccurrence
verification:
  alignment: pending
---

# Real Grassmannian occurrence for even dominant weights

Let $K=\operatorname{SO}(n)$ and fix paired isotropic coordinates
with one possible unpaired coordinate. Order the positive coordinates
by decreasing height, and write $p_i$ and $p_i'$ for a positive
coordinate and its opposite. Fix a coordinate block $A$ containing
$p_i'$ for the first $q$ planes and containing none of the $p_i$.

**Proposition.** Every even dominant weight vanishing after the $q$th
coordinate occurs in the smooth compact-finite functions on the
Grassmannian for $A$. In the presence of an unpaired coordinate,
assume all highest-weight coordinates are nonnegative. In the
even-dimensional case either sign of the last coordinate is allowed.

**Proof.** Fix the comparison between the paired matrix Lie algebra
and the actual complexified compact differential. Test the joint
eigenvalues on the diagonal generators and the positive root
generators, imposing zero eigenvalues on the positive root generators.
For an exterior column of degree $d\le q$, the corresponding
highest-weight vector is a nonzero multiple of the square of an
isotropic wedge. The planes used by this wedge lie in the support of
the column, hence each plane is split by $A$. The exterior pairing
is invariant under the block subgroup and has nonzero value at the
highest-weight vector. All the columns are therefore spherical for
the same family of Lie algebra elements. Every weight under
consideration is their sum. The addition and realization proposition
gives the asserted irreducible compact type in the Grassmannian
functions. $\square$

**Corollary.** In real dimensions $2r$ and $2r+1$, take the
coordinate block $A$ of the first real coordinates of the first
$q$ pairs for $0\le q\le r$. Every even dominant weight supported on
those pairs occurs in the smooth compact-finite Grassmannian
functions for $A$.

**Proof.** Use the standard paired coordinate equivalences and the
positive heights $r-i$ for indices $0\le i<r$. These heights give
the required ordering and their negatives give the heights on the
opposite coordinates. The definition of $A$ supplies the split
planes. In odd dimension the unpaired coordinate has height zero,
and dominance includes nonnegativity of the final coordinate.
The proposition applies. $\square$
