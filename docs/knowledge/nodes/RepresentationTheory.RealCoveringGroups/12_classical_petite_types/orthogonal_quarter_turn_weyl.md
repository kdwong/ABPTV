---
id: unitary_shimura.orthogonal_quarter_turn_weyl
title: Weyl action of the orthogonal quarter rotations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_rank_one_rotations
- unitary_shimura.orthogonal_product_split_diagonal
- unitary_shimura.orthogonal_weyl_petiteness
- unitary_shimura.type_b_original_cartan
- unitary_shimura.classical_signed_weyl_groups
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalBasedQuarterTurns
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
  declarations:
  - Langlands.RealCoveringGroups.exists_typeB_prescribedQuarter_reflection_of_projection
  - Langlands.RealCoveringGroups.signedPermutationWeylEquiv_of_rootSetB_simple
  - Langlands.RealCoveringGroups.exists_typeB_prescribedQuarter_weylEquiv_of_projection
verification:
  alignment: pending
---

# Weyl action of the orthogonal quarter rotations

Let $`e\colon J\hookrightarrow T`$ be the shared-coordinate embedding of a compact orthogonal product. Let $`N`$ be the compact stabilizer of the split diagonal directions and give it the signed coordinate action of the [[node:unitary_shimura.orthogonal_product_split_diagonal|split normalizer comparison]].

**Proposition.** Let $`a,b\in J`$ be distinct. For the curve rotating $`(e(a),e(b))`$ in the positive factor and $`(a,b)`$ in the negative factor, at the parameter $`\pi/2`$ the pair belongs to $`N`$. If the rotations have the same orientation, the signed Weyl image is the transposition $`(a,b)`$ with trivial signs. If the orientations are opposite, the image is the transposition $`(a,b)`$ with both signs at $`a,b`$ equal to $`-1`$. For the doubled curve in the positive factor with plane spanned by one coordinate outside $`e(J)`$ and the coordinate $`e(a)`$, the image at $`\pi/2`$ is the single sign change at $`a`$.

**Proof.** Each quarter turn has the same permutation on the shared plane. In positive orientation the first column carries sign $`-1`$ and the second sign $`1`$. Reversing the orientation exchanges those signs. The two sets of shared columns therefore have a common permutation, so the pair belongs to $`N`$. Each signed Weyl coefficient is the product of the corresponding two column signs. Equal orientations give products $`1`$, and opposite orientations give products $`-1`$ on the two plane coordinates and $`1`$ elsewhere. For the doubled curve the positive factor has angle $`\pi`$ at parameter $`\pi/2`$. It negates both coordinates of its plane and fixes the other coordinates. Only one negated coordinate is shared, and the negative factor is the identity, so the signed Weyl image negates exactly $`a`$. $`\square`$

**Corollary.** Fix an identification of the compact Weyl quotient with
a based root Weyl group that sends the standard signed reflections to
the simple root reflections. In types $`B`$ and $`D`$, the equal-orientation
rotation on each consecutive pair gives the corresponding chain
reflection. The doubled rotation in the extra positive direction and
the last shared direction gives the short reflection in type $`B`$.
The opposite-orientation rotation on the last pair gives the fork
reflection in type $`D`$. Each conclusion holds at either overall
orientation of the rotation.

**Proof.** The signed permutations in the proposition are the standard
simple reflections in their respective coordinates. Changing the overall
orientation replaces the compact quarter turn by its inverse. Its image
is unchanged since each simple reflection is an involution. $`\square`$

**Proposition.** Suppose that the compact projection for the paired
type $`B`$ Cartan identifies the original compact normalizer quotient
with the signed permutation group, by projection on representatives.
Suppose that its matrix realization on the real identity component
has the prescribed Lie differential. Then the quotient isomorphism
followed by the signed coordinate identification of the root Weyl
group sends each prescribed quarter rotation to the reflection in
its root.

**Proof.** Fix a root $`\alpha`$. On the split Cartan, conjugation
by the exponential of $`\pi/2`$ times the normalized compact generator
is the map $`H\mapsto H-\alpha(H)\alpha^\vee`$, by the rank-one
conjugation formula. The upper-right block of this identity gives
the action on the paired diagonal directions. Therefore the
projected compact matrix stabilizes the split directions, and its
signed permutation acts by the given coroot reflection. The split
torus is the inverse image of the paired Cartan matrices, so the
original quarter turn normalizes that torus. On the dual basis
the action is the root reflection. Faithfulness on the weight
space gives the desired identity in the root Weyl group.
$`\square`$

**Corollary.** For the original split type $`B`$ group, consider the
image of the compact identity component in the real identity
component. Its normalizer of the split torus in the real identity
component, modulo the intersection with that torus, is isomorphic
to the root Weyl group. The isomorphism sends each prescribed
quarter rotation to the reflection in its root.

**Proof.** Choose the original paired Lie coordinates compatible
with the given Cartan and involution. The odd orthogonal matrix
realization on the real identity component and the compact
projection give the normalizer comparison in the proposition.
Each prescribed curve lies in the compact identity component
because it is continuous and begins at the identity. The comparison
therefore applies to its value at $`\pi/2`$, with the given original
split torus. $`\square`$

The earlier Lean edition contains supporting arguments in [`TypeBOriginalFullNormalizer.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalFullNormalizer.lean#L46) and [`TypeBOriginalRotationNormalizer.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalRotationNormalizer.lean#L46).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/orthogonal_quarter_turn_weyl.md) includes supplementary proofs for this entry.
