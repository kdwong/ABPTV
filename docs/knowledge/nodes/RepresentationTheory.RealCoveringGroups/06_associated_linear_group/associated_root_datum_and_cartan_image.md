---
id: unitary_shimura.associated_root_datum_and_cartan_image
title: The Associated Root Datum and Cartan Image
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- root_data.root_data
- unitary_shimura.lattice_radical
- unitary_shimura.normalized_coroot_form
- unitary_shimura.original_cartan_rank_one_calculations
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedRootDatum
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairingMetaplecticParity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAssociatedCartanImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedPositiveCartanImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanCenterFactors
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NestedCartanCoverCenter
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanImageTransport
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanImageAssembly
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairingLengthComparison
  declarations:
  - Langlands.RealCoveringGroups.integralCoweightLattice
  - Langlands.RealCoveringGroups.associatedCocharacterLattice
  - Langlands.RealCoveringGroups.associatedLatticeMap
  - Langlands.RealCoveringGroups.rootOnCoweightLattice
  - Langlands.RealCoveringGroups.rootDatumOnCoweightLattice
  - Langlands.RealCoveringGroups.associatedScaling
  - Langlands.RealCoveringGroups.associatedDualScaling
  - Langlands.RealCoveringGroups.associatedDualScaling_root
  - Langlands.RealCoveringGroups.associatedDualScaling_reflection
  - Langlands.RealCoveringGroups.relativeRootLength_eq_one_or_half
  - Langlands.RealCoveringGroups.exists_relativeRootLength_eq_one_or_third
  - Langlands.RealCoveringGroups.metaplectic_iff_odd_of_root_cases
  - Langlands.RealCoveringGroups.associatedRootDatum
  - Langlands.RealCoveringGroups.associatedDualRootDatum
  - Langlands.RealCoveringGroups.associatedRootDatum_pairing_scale
  - Langlands.RealCoveringGroups.associatedDualRootDatum_pairing_scale
  - Langlands.RealCoveringGroups.associatedRootDatum_pairing_scale_of_real
  - Langlands.RealCoveringGroups.associatedDualRootDatum_pairing_scale_of_real
  - Langlands.RealCoveringGroups.associated_pairing_scale_of_real
  - Langlands.RealCoveringGroups.associatedDualScaling_multiplier_of_maximal
  - Langlands.RealCoveringGroups.associatedParameterMap_apply_coroot
  - Langlands.RealCoveringGroups.mem_range_associatedLatticeMap_iff
  - Langlands.RealCoveringGroups.exists_original_associated_cartan_images
  - Langlands.RealCoveringGroups.ForAssociatedRootDatum
  - Langlands.RealCoveringGroups.map_splitTorus_identityComponent_of_surjective_differential
  - Langlands.RealCoveringGroups.associatedCartanMap_identityComponent_retained
  - Langlands.RealCoveringGroups.associatedCartanMap_identityComponent_dual
  - Langlands.RealCoveringGroups.square_mem_doubleCover_center_image
  - Langlands.RealCoveringGroups.mem_doubleCover_center_image_iff_factors
  - Langlands.RealCoveringGroups.splitTorus_identityComponent_le_doubleCover_center_image
  - Langlands.RealCoveringGroups.mem_splitTorus_doubleCover_center_image_iff_factors
  - Langlands.RealCoveringGroups.exists_nested_preimage_equiv
  - Langlands.RealCoveringGroups.map_center_nested_preimage_eq
  - Langlands.RealCoveringGroups.compact_center_image_of_ambient_equality
  - Langlands.RealCoveringGroups.range_comp_eq_original_center_image
  - Langlands.RealCoveringGroups.range_splitTorusMap_eq_doubleCover_center_image
  - Langlands.RealCoveringGroups.original_splitCartan_image_eq_center_image
  - Langlands.RealCoveringGroups.rootForm_root_self_eq_cast_of_pairingIn
  - Langlands.RealCoveringGroups.relativeRootLength_eq_real_ratio_of_pairingIn
  - Langlands.RealCoveringGroups.maximal_root_length_iff_of_pairingIn
  - Langlands.RealCoveringGroups.all_relativeRootLength_eq_one_iff_of_pairingIn
  - Langlands.RealCoveringGroups.isG2_iff_of_pairingIn
  - Langlands.RealCoveringGroups.cast_posRootForm_rootLength
  - Langlands.RealCoveringGroups.posRootForm_rootLength_le_iff
  - Langlands.RealCoveringGroups.relativeRootLength_eq_one_iff_maximal
  - Langlands.RealCoveringGroups.relativeRootLength_eq_one_or_third_of_maximal
  - Langlands.RealCoveringGroups.isG2_or_maximal_iff_odd_reciprocal
  - Langlands.RealCoveringGroups.exists_integral_relativeRootLength_reciprocal
  - Langlands.RealCoveringGroups.metaplectic_iff_odd_reciprocal_of_root_criterion
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 6.1, equation (6.2), and Lemma 6.3, pp. 719–720; equation (3.3), p. 707
generality:
  reviewed: true
  prompt: Which hypotheses enter the Cartan image comparison?
  verdict: The comparison in split Cartan coordinates assumes the commutator formula. For the original connected
    double cover the geometric theorem derives the formula and proves the two images on the embedded Cartans.
tags:
- unitary-shimura
- abptv
---

# The Associated Root Datum and Cartan Image

**Source in ABPTV.** The root datum and lattice map are those of
[Definition 6.1](https://doi.org/10.1090/S0894-0347-06-00530-3) and equation (6.2), pp. 719–720. The two Cartan image
equalities are [Lemma 6.3](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 719–720. The comparison in split Cartan
coordinates uses the commutator formula (3.3), p. 707.
[ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3)

## Definitions

Let $`\Delta`$ be a finite reduced irreducible crystallographic root
system with rational root and coroot spaces $`X`$ and $`Y`$, in perfect
duality. Write $`R^\vee`$ for the coroot lattice, $`P^\vee`$ for the
lattice of elements of $`Y`$ pairing integrally with all roots, and
$`P`$ for the lattice of elements of $`X`$ pairing integrally with all
coroots. Normalize the invariant root form to give the long roots
squared length $`2`$. Let $`\Gamma:X\to Y`$ be its polarization through
the perfect pairing. Write $`t(\alpha)`$ for the ratio of the squared
length of a long root to the squared length of $`\alpha`$. Let $`B`$
be the form on $`Y`$ given by $`B(\Gamma x,y)=\langle x,y\rangle`$.

When $`\Delta`$ is simply laced or of type $`G_2`$, let
$`\Delta^\sharp=\Delta`$, let $`\psi_{\mathbb Q}=2\mathrm{id}_Y`$,
and set

$$
L=\lbrace y\in P^\vee:\psi_{\mathbb Q}(y)\in R^\vee\rbrace.
$$

In the remaining cases let $`\Delta^\sharp=\Delta^\vee`$, let
$`\psi_{\mathbb Q}=2\Gamma`$, and set

$$
L=\lbrace x\in P:\psi_{\mathbb Q}(x)\in R^\vee\rbrace.
$$

Write $`\Psi:L\to R^\vee`$ for the restriction of $`\psi_{\mathbb Q}`$
and $`\overline\Psi:L/2L\to R^\vee/2R^\vee`$ for its reduction modulo
two. On the split real tori specified by the two lattices, the
induced map is $`\mathrm{id}_{\mathbb R^\times}\otimes\Psi`$.

## Proposition

The lattice $`L`$ lies between the coroot and coweight lattices of
$`\Delta^\sharp`$. Its integral dual $`\mathrm{Hom}_{\mathbb Z}(L,\mathbb Z)`$,
together with $`L`$, the evaluation pairing, and the roots and
coroots induced by $`\Delta^\sharp`$, forms a root datum. The rational
map $`\psi_{\mathbb Q}`$ is invertible and intertwines the corresponding
root reflections. For every $`\alpha\in\Delta`$,

$$
\psi_{\mathbb Q}((\alpha^\sharp)^\vee)=
\begin{cases}
2\alpha^\vee & \text{if the original system is retained},\\
2t(\alpha)^{-1}\alpha^\vee & \text{if the dual system is used}.
\end{cases}
$$

The transpose of the complex scalar extension evaluates on each
associated coroot by the same factor.

Write $`d_i`$ for this factor at a simple root $`\alpha_i`$. The Cartan
entries of the original and associated systems satisfy
$`d_i c^\sharp_{ij}=d_j c_{ij}`$. In the retained case $`d_i=2`$ for every
$`i`$ and the pairings agree. In the dual case the Cartan entries are
transposed. The identity then follows from the invariance of the
root form, since $`d_i`$ is proportional to the squared length of
$`\alpha_i`$.

Under a bijection of the rational root indices with the real root
indices that preserves all integral Cartan entries, the same identity
holds with the Cartan entries of the real root system. The multiplier
is two for a long root or for any root in type $`G_2`$, and one otherwise.

**Proof.** The invariant form gives
$`\Gamma(\alpha)=t(\alpha)^{-1}\alpha^\vee`$. Since the form is
reflection invariant, $`\Gamma`$ intertwines the action on the root
space with the action on the coroot space. In the unchanged system
the image of a coroot is twice the original coroot. In the dual
system the image of the coroot corresponding to $`\alpha`$ is
$`2\Gamma(\alpha)`$. The possible values of $`t(\alpha)`$ in this
case are $`1`$ and $`2`$, so this image belongs to $`R^\vee`$.
Thus $`L`$ contains every associated coroot and is contained in the
associated coweight lattice by definition. It embeds in $`R^\vee`$
under $`\Psi`$, so it is finite free over $`\mathbb Z`$. The
evaluation pairing with its integral dual is perfect. Restricting
each root functional to $`L`$ preserves the root-coroot pairings and
the reflection identities. These restricted functionals remain
distinct because the associated coroots span the rational coroot
space. The integral Cartan entries determine the comparison of root
lengths and the occurrence of type $`G_2`$. In the retained system all
roots satisfy the real criterion for multiplier two. In the dual system
twice the relative squared length is two at long roots and one at short
roots. Transporting the Cartan entries along the bijection gives the
asserted real comparison. The scalar extension is invertible because
$`\psi_{\mathbb Q}`$ is a linear isomorphism. The transpose formula
follows by evaluation. $`\square`$

## Proposition

The form $`B`$ takes integral values on $`R^\vee`$, and

$$
\Psi(L)=\lbrace x\in R^\vee:B(x,R^\vee)\subseteq 2\mathbb Z\rbrace.
$$

Consequently, the image of $`\overline\Psi`$ is the radical of
$`B\bmod 2`$. In type $`G_2`$ this image is trivial.

Suppose that a central double cover of $`R^\vee/2R^\vee`$ has
nonidentity kernel element $`z`$, and that the commutator of lifts
of $`\bar x,\bar y`$ is $`z^{B(x,y)}`$. Then
$`\mathrm{im}\overline\Psi`$ is the projection of the center.
More generally, let $`U^\sharp`$ and $`U`$ be abelian groups, and
let $`f:U^\sharp\to U`$ be a surjective homomorphism. Suppose a
central double cover of $`U\times(R^\vee/2R^\vee)`$ has the same
commutator formula on lifts of $`(u,\bar x)`$ and $`(v,\bar y)`$.
Then the image of $`f\times\overline\Psi`$ is the projection of
the center. In split Cartan coordinates $`U^\sharp`$ and $`U`$
are the positive factors.

**Proof.** Integrality of $`B`$ and the asserted image in the dual case follow from
[[node:unitary_shimura.normalized_coroot_form|the normalized coroot form and its even lattice]].

In the unchanged cases the inverse image is $`x/2`$. Since $`B`$
is symmetric and $`t(\alpha)`$ is odd, $`B(x,\alpha^\vee)`$ is
even exactly when $`\langle\alpha,x\rangle`$ is even. These
conditions for all $`\alpha`$ are equivalent to $`x/2\in P^\vee`$.
In type $`G_2`$ the Cartan matrix of the long and short simple
roots is


$$
\begin{pmatrix}2&-3\\-1&2\end{pmatrix}.
$$


Its integral inverse shows that $`P^\vee=R^\vee`$. Hence $`L=R^\vee`$
and $`\Psi`$ induces zero on the quotient modulo two.

The radical and compact center assertions follow from the
[[node:unitary_shimura.lattice_radical|lattice-radical and commutator identities]].
For the product cover a lift of $`(u,\bar x)`$ is central exactly
when $`B(x,y)`$ is even for every $`y\in R^\vee`$. Surjectivity of
$`f`$ gives every first coordinate, and the radical identity gives
precisely the allowed second coordinates. $`\square`$

## Scope

Given a split realization of the associated root datum,
For a property $`F(D,\psi)`$ of a root datum and its cocharacter map,
`ForAssociatedRootDatum` asserts $`F(D,\psi)`$ for the pair prescribed
by [Definition 6.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 719–720. It uses the original datum in the simply laced and
$`G_2`$ cases and the dual datum in all other cases. In either case the
range of $`\psi`$ consists of precisely the cocharacters whose integral
pairings with the entire coroot lattice are even.

`exists_original_associated_cartan_images` proves both Cartan image
equalities for the original connected double cover. The proof identifies
the prescribed cocharacter homomorphism using the differential of the
original Cartan inclusion. It derives the covering commutator formula
from the metaplectic-root criterion for the original cover.

**Lemma.** For either associated root datum, let $`\Psi`$ be a morphism
of the prescribed real split tori $`H^\sharp\to H`$ inducing the specified map
on cocharacters. Then
$`\Psi(H^\sharp(\mathbb R)^\circ)=H(\mathbb R)^\circ`$.

**Proof.** The cocharacter map becomes an isomorphism after tensoring
with $`\mathbb R`$, so its differential is surjective. In split coordinates,
the exponential map from the real Lie algebra onto the positive torus
is surjective. Lifting a logarithm through the differential and applying
the exponential proves surjectivity onto the identity component. The
reverse inclusion follows from connectedness. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/06_associated_linear_group/associated_root_datum_and_cartan_image.md) includes supplementary proofs for this entry.
