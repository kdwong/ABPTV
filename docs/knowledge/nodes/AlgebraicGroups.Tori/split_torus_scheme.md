---
id: tori.split_torus_scheme
title: Split tori as the existing group schemes
kind: definition
status: formalized
primary_topic: AlgebraicGroups.Tori
topics:
- AlgebraicGroups.Tori
uses:
- tori.split_torus
- affine_group_schemes.group_algebra_scheme
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701; Definitions 1.6-1.7, pp. 704-705
  - artifact: conrad-reductive-group-schemes
    locator: Sections 1.1 and 5.1, split tori D(M) for finite free integer lattices
generality:
  reviewed: true
  prompt: Is splitness an actual group-scheme isomorphism to the existing split torus?
  verdict: The lattice is bundled and the isomorphism is in the existing category
    of group objects. No new group law or coordinate replacement is supplied.
tags:
- split-tori
- group-schemes
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.Tori.SplitTorusScheme
  declarations:
  - Langlands.Tori.IsSplitTorus
  - Langlands.Tori.isSplitTorus_splitTorus
  - Langlands.Tori.IsSplitTorus.of_iso
  - Langlands.Tori.isSplitTorus_iff_of_iso
  - Langlands.Tori.IsTorusSplitBy
  - Langlands.Tori.IsTorusSplitBy.of_iso
  - Langlands.Tori.isTorusSplitBy_iff_of_iso
  - Langlands.Tori.splitTorusPresentation
  - Langlands.Tori.isSplitTorus_spec
---

# Split tori as the existing group schemes

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701; Definitions 1.6-1.7, pp. 704-705. This is standard algebraic background for the split algebraic tori and their character lattices used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $k$ be a field. A **lattice** means a finitely generated free abelian
group. For a lattice $M$, let $D_k(M)$ be the existing
[[node:affine_group_schemes.group_algebra_scheme|diagonalizable group scheme]]
$\operatorname{Spec}k[M]$, with its specified group law.

**Definition.** A group scheme $T$ over $k$ is a **split torus** if there
exist a lattice $M$ and an isomorphism of group schemes
$$
T\simeq D_k(M).
$$
If $E/k$ is a field extension, then $T$ is a **torus split by $E$** if
its actual base change $T_E$ is a split torus over $E$.

These definitions retain the existing split-torus construction, including
its group law. A coordinate-algebra characterization must be compared
with this group-scheme definition before it is used as an identification.

**Proposition.** For every lattice $M$, the existing $D_k(M)$ is a split
torus. Isomorphisms of group schemes preserve splitness and the property
of being split by a specified extension $E/k$.

**Proof.** The identity isomorphism supplies the first assertion.
Composition of the specified group-scheme isomorphisms gives the second.
Apply the actual pullback functor to an isomorphism to obtain the same
assertion after extension to $E$. $\square$

**Proposition.** Let $A$ be a commutative Hopf algebra over $k$ satisfying
the existing split-torus-algebra condition. Its canonical character
evaluation gives an isomorphism of bialgebras
$$
k[X^*(A)]\simeq A,
$$
where $X^*(A)$ is the existing character lattice. Consequently the existing
Hopf-spectrum group scheme of $A$ is a split torus, with its original
group law.

**Proof.** The split-torus-algebra condition states that canonical
character evaluation is bijective and that its character group is a
finite free integer lattice. The evaluation bialgebra homomorphism is
therefore an isomorphism. On the existing functors of points, precomposition
with this isomorphism and its inverse gives mutually inverse group homomorphisms, since
precomposition with a bialgebra homomorphism preserves convolution.
The fully faithful Yoneda functor gives the required isomorphism of the
existing group schemes. Its target is $D_k(X^*(A))$. $\square$

This proves the stated direction from the existing algebra predicate;
it does not assert an unproved converse or identify unrelated group laws.
