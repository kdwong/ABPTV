---
id: unitary_shimura.classical_signed_weyl_groups
title: Weyl groups in standard signed coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- root_data.standard_coordinate_root_sets
- unitary_shimura.signed_subset_representations
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Sections 9.1 and 10, pp. 727–729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedCoordinateAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedPermutationGenerators
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSignedWeyl
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalQuarterCartanAction
  declarations:
  - Langlands.RealCoveringGroups.signedCoordinateRepresentation
  - Langlands.RealCoveringGroups.signedCoordinateRepresentation_injective
  - Langlands.RealCoveringGroups.signedBasisLinearEquiv
  - Langlands.RealCoveringGroups.signedBasisLinearEquiv_injective
  - Langlands.RealCoveringGroups.signedBasisLinearEquiv_apply_basis
  - Langlands.RealCoveringGroups.totalCoordinateSign_eq_one_iff_prod
  - Langlands.RealCoveringGroups.evenSignedPermutation_le_of_swaps_doubleFlips
  - Langlands.RealCoveringGroups.signedPermutationWeylEquiv_of_rootSetB
  - Langlands.RealCoveringGroups.signedPermutationWeylEquiv_of_rootSetB_weight
  - Langlands.RealCoveringGroups.signedPermutationWeylEquiv_of_rootSetB_swap
  - Langlands.RealCoveringGroups.signedPermutationWeylEquiv_of_rootSetB_flip
  - Langlands.RealCoveringGroups.signedBasisLinearEquiv_eq_rootReflection_of_coreflection
  - Langlands.RealCoveringGroups.signedPermutationWeylEquiv_of_rootSetC
  - Langlands.RealCoveringGroups.signedPermutationWeylEquiv_of_rootSetC_weight
  - Langlands.RealCoveringGroups.signedPermutationWeylEquiv_of_rootSetC_swap
  - Langlands.RealCoveringGroups.signedPermutationWeylEquiv_of_rootSetC_flip
  - Langlands.RealCoveringGroups.evenSignedPermutationWeylEquiv_of_rootSetD
  - Langlands.RealCoveringGroups.evenSignedPermutationWeylEquiv_of_rootSetD_weight
verification:
  alignment: pending
---

# Weyl groups in standard signed coordinates

**Proposition.** Let $`P`$ be a finite real root system on a vector space $`V`$
with basis $`(e_i)_{i\in I}`$ indexed by a nonempty finite set $`I`$. Suppose
that the set of roots is $`R_B(e)`$, $`R_C(e)`$, or $`R_D(e)`$, respectively.
In the first two cases take $`I=\lbrace1,\ldots,n\rbrace`$. The Weyl group of $`P`$
is isomorphic to $`B_I`$ in types $`B`$ and $`C`$ and to $`D_I`$ in type $`D`$.
In each case the isomorphism identifies the action on $`V`$ with

$$
(\varepsilon,p)e_i=\varepsilon_{p(i)}e_{p(i)}.
$$

**Proof.** The signed coordinate action is faithful since the image of
each basis vector determines its destination and the corresponding sign.
The action preserves each indicated set of roots. For a finite spanning
root system, a linear automorphism that preserves the root set determines
a unique automorphism of the root pairing. The resulting homomorphism
from $`B_I`$ to the automorphism group of $`P`$ is injective.

For $`i\ne j`$, the reflection for $`e_i-e_j`$ exchanges $`e_i`$ and $`e_j`$.
In type $`B`$ the reflection for $`e_i`$ changes the sign of $`e_i`$,
and in type $`C`$ the reflection for $`2e_i`$ acts in the same manner.
These formulas follow by using the functionals $`e_i^*-e_j^*`$,
$`2e_i^*`$, and $`e_i^*`$ in the respective reflection formulas, where
$`(e_i^*)`$ is the dual basis. Each displayed reflection preserves the roots,
and its defining functional is therefore the coroot by uniqueness.
The indicated reflections generate $`B_I`$. Every root in these two cases
is a signed permutation of one of the displayed roots, so every root
reflection belongs to the image of $`B_I`$.

In type $`D`$, the reflection for $`a e_i+b e_j`$, with $`a,b\in\lbrace1,-1\rbrace`$,
has coroot $`a e_i^*+b e_j^*`$. It exchanges $`e_i`$ and $`e_j`$ with
sign $`-ab`$ on both images and fixes all other basis vectors. Thus it
belongs to $`D_I`$. The product of the reflections for $`e_i+e_j`$ and
$`e_i-e_j`$ changes the signs of both $`e_i`$ and $`e_j`$. All pure transpositions
and all double sign changes consequently belong to the Weyl group.
To express an even sign vector as a product of double sign changes,
fix $`i_0\in I`$ and multiply the changes at $`(i,i_0)`$ over all negative
coordinates $`i`$ of the vector. The total number of negative coordinates
is even, so the resulting sign at $`i_0`$ is also the prescribed one.
Together with the transpositions these elements generate $`D_I`$.
This completes the proof. $`\square`$

**Corollary.** Let the root pairing on $`V^*`$ and $`V`$ be evaluation.
If a signed permutation in coordinates on $`V`$ acts by the coroot
reflection for a root $`\alpha`$, its action on the dual basis is the
root reflection for $`\alpha`$.

**Proof.** Write the signed permutation as $`(\varepsilon,p)`$. Its
action in dual coordinates is the inverse dual action, sending the
$`i`$th dual basis vector to $`\varepsilon_{p(i)}`$ times the $`p(i)`$th.
The coroot reflection is an involution, and its dual acts by
$`u\mapsto u-u(\alpha^\vee)\alpha`$ for $`u\in V^*`$. This is the root
reflection by the evaluation pairing. $`\square`$
