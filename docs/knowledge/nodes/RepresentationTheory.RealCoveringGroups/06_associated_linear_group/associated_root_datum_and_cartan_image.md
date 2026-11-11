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
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedRootDatum
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanImage
  declarations:
    - Langlands.RealCoveringGroups.integralCoweightLattice
    - Langlands.RealCoveringGroups.associatedCocharacterLattice
    - Langlands.RealCoveringGroups.associatedLatticeMap
    - Langlands.RealCoveringGroups.rootOnCoweightLattice
    - Langlands.RealCoveringGroups.rootDatumOnCoweightLattice
    - Langlands.RealCoveringGroups.relativeRootLength
    - Langlands.RealCoveringGroups.normalizedWeightToCoweight
    - Langlands.RealCoveringGroups.associatedScaling
    - Langlands.RealCoveringGroups.associatedDualScaling
    - Langlands.RealCoveringGroups.associatedDualScaling_root
    - Langlands.RealCoveringGroups.associatedDualScaling_reflection
    - Langlands.RealCoveringGroups.relativeRootLength_eq_one_or_half
    - Langlands.RealCoveringGroups.exists_relativeRootLength_eq_one_or_third
    - Langlands.RealCoveringGroups.integralCoweightLattice_eq_corootSpan_of_isG2
    - Langlands.RealCoveringGroups.associatedRootDatum
    - Langlands.RealCoveringGroups.associatedDualRootDatum
    - Langlands.RealCoveringGroups.associatedParameterMap_apply_coroot
    - Langlands.RealCoveringGroups.associatedCompactCartanMap
    - Langlands.RealCoveringGroups.associatedRealCartanMap
    - Langlands.RealCoveringGroups.range_associatedCompactCartanMap_eq_map_center
    - Langlands.RealCoveringGroups.range_prod_associatedCompactCartanMap_eq_map_center
    - Langlands.RealCoveringGroups.normalizedCorootForm
    - Langlands.RealCoveringGroups.integralNormalizedCorootForm
    - Langlands.RealCoveringGroups.mem_range_associatedDualLatticeMap_iff
    - Langlands.RealCoveringGroups.mem_range_associatedLatticeMap_iff
    - Langlands.RealCoveringGroups.associatedCompactCartanMap_eq_zero_of_isG2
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
  prompt: "Which hypotheses enter the Cartan image comparison?"
  verdict: "The two lattice computations are separate from the double cover comparison. The commutator formula and the identification with the split Cartan factors remain explicit."
tags:
  - unitary-shimura
  - abptv
---

# The Associated Root Datum and Cartan Image

**Source in ABPTV.** The root datum and lattice map are those of
Definition 6.1 and equation (6.2), pp. 719–720. The center comparison
gives Lemma 6.3 in split Cartan coordinates, under the commutator
formula (3.3), p. 707.
[ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3)

## Definitions

Let \(\Delta\) be a finite reduced irreducible crystallographic root
system with rational root and coroot spaces \(X\) and \(Y\), in perfect
duality. Write \(R^\vee\) for the coroot lattice, \(P^\vee\) for the
lattice of elements of \(Y\) pairing integrally with all roots, and
\(P\) for the lattice of elements of \(X\) pairing integrally with all
coroots. Normalize the invariant root form to give the long roots
squared length \(2\). Let \(\Gamma:X\to Y\) be its polarization through
the perfect pairing. Write \(t(\alpha)\) for the ratio of the squared
length of a long root to the squared length of \(\alpha\). Let \(B\)
be the form on \(Y\) given by \(B(\Gamma x,y)=\langle x,y\rangle\).

When \(\Delta\) is simply laced or of type \(G_2\), let
\(\Delta^\sharp=\Delta\), let \(\psi_{\mathbb Q}=2\operatorname{id}_Y\),
and set
\[
L=\{y\in P^\vee:\psi_{\mathbb Q}(y)\in R^\vee\}.
\]
In the remaining cases let \(\Delta^\sharp=\Delta^\vee\), let
\(\psi_{\mathbb Q}=2\Gamma\), and set
\[
L=\{x\in P:\psi_{\mathbb Q}(x)\in R^\vee\}.
\]
Write \(\Psi:L\to R^\vee\) for the restriction of \(\psi_{\mathbb Q}\)
and \(\overline\Psi:L/2L\to R^\vee/2R^\vee\) for its reduction modulo
two. On the split real tori specified by the two lattices, the
induced map is \(\operatorname{id}_{\mathbb R^\times}\otimes\Psi\).

## Proposition

The lattice \(L\) lies between the coroot and coweight lattices of
\(\Delta^\sharp\). Its integral dual \(\operatorname{Hom}_{\mathbb Z}(L,\mathbb Z)\),
together with \(L\), the evaluation pairing, and the roots and
coroots induced by \(\Delta^\sharp\), forms a root datum. The rational
map \(\psi_{\mathbb Q}\) is invertible and intertwines the corresponding
root reflections. For every \(\alpha\in\Delta\),
\[
\psi_{\mathbb Q}((\alpha^\sharp)^\vee)=
\begin{cases}
2\alpha^\vee & \text{if the original system is retained},\\
2t(\alpha)^{-1}\alpha^\vee & \text{if the dual system is used}.
\end{cases}
\]
The transpose of the complex scalar extension evaluates on each
associated coroot by the same factor.

**Proof.** The invariant form gives
\(\Gamma(\alpha)=t(\alpha)^{-1}\alpha^\vee\). Since the form is
reflection invariant, \(\Gamma\) intertwines the action on the root
space with the action on the coroot space. In the unchanged system
the image of a coroot is twice the original coroot. In the dual
system the image of the coroot corresponding to \(\alpha\) is
\(2\Gamma(\alpha)\). The possible values of \(t(\alpha)\) in this
case are \(1\) and \(2\), so this image belongs to \(R^\vee\).
Thus \(L\) contains every associated coroot and is contained in the
associated coweight lattice by definition. It embeds in \(R^\vee\)
under \(\Psi\), so it is finite free over \(\mathbb Z\). The
evaluation pairing with its integral dual is perfect. Restricting
each root functional to \(L\) preserves the root-coroot pairings and
the reflection identities. These restricted functionals remain
distinct because the associated coroots span the rational coroot
space. The scalar extension is invertible because
\(\psi_{\mathbb Q}\) is a linear isomorphism. The transpose formula
follows by evaluation. \(\square\)

## Proposition

The form \(B\) takes integral values on \(R^\vee\), and
\[
\Psi(L)=\{x\in R^\vee:B(x,R^\vee)\subseteq 2\mathbb Z\}.
\]
Consequently, the image of \(\overline\Psi\) is the radical of
\(B\bmod 2\). In type \(G_2\) this image is trivial.

Suppose that a central double cover of \(R^\vee/2R^\vee\) has
nonidentity kernel element \(z\), and that the commutator of lifts
of \(\bar x,\bar y\) is \(z^{B(x,y)}\). Then
\(\operatorname{im}\overline\Psi\) is the projection of the center.
More generally, let \(U^\sharp\) and \(U\) be abelian groups, and
let \(f:U^\sharp\to U\) be a surjective homomorphism. Suppose a
central double cover of \(U\times(R^\vee/2R^\vee)\) has the same
commutator formula on lifts of \((u,\bar x)\) and \((v,\bar y)\).
Then the image of \(f\times\overline\Psi\) is the projection of
the center. In split Cartan coordinates \(U^\sharp\) and \(U\)
are the positive factors.

**Proof.** For every root \(\alpha\) and \(y\in R^\vee\),
\[
B(\alpha^\vee,y)=t(\alpha)\langle\alpha,y\rangle\in\mathbb Z.
\]
The coroots generate \(R^\vee\), which proves integrality. In the
dual case, for \(x\in R^\vee\), the unique inverse image under
\(\psi_{\mathbb Q}\) is \(\Gamma^{-1}(x/2)\). Its pairing with
\(y\in R^\vee\) is \(B(x,y)/2\). It therefore belongs to \(P\)
exactly when \(B(x,R^\vee)\subseteq 2\mathbb Z\).

In the unchanged cases the inverse image is \(x/2\). Since \(B\)
is symmetric and \(t(\alpha)\) is odd, \(B(x,\alpha^\vee)\) is
even exactly when \(\langle\alpha,x\rangle\) is even. These
conditions for all \(\alpha\) are equivalent to \(x/2\in P^\vee\).
In type \(G_2\) the Cartan matrix of the long and short simple
roots is
\(\begin{pmatrix}2&-3\\-1&2\end{pmatrix}\).
Its integral inverse shows that \(P^\vee=R^\vee\). Hence \(L=R^\vee\)
and \(\Psi\) induces zero on the quotient modulo two.

The radical and compact center assertions follow from the
[[node:unitary_shimura.lattice_radical|lattice-radical and commutator identities]].
For the product cover a lift of \((u,\bar x)\) is central exactly
when \(B(x,y)\) is even for every \(y\in R^\vee\). Surjectivity of
\(f\) gives every first coordinate, and the radical identity gives
precisely the allowed second coordinates. \(\square\)

## Scope

The construction and comparisons concern a specified rational root
system and its lattices. Realizing the root datum by a split group
requires the existence theorem for split reductive groups. Applying
the Cartan comparison to the original groups requires the
identification of the prescribed rational map with the differential
on the original split tori, and the covering commutator formula.
The replacement of the factors in the coroot formula by the
metaplectic-root criterion uses the identification of metaplectic
roots in the original cover.
