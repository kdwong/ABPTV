---
id: unitary_shimura.spin_pseudospherical_central_characters
title: Exceptional genuine pseudospherical classes in the original Spin family
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_real_group_definition
- unitary_shimura.pseudospherical_types
- unitary_shimura.pseudospherical_extension
- unitary_shimura.pseudospherical_class_count
- unitary_shimura.exceptional_coroot_parity_quotients
- unitary_shimura.transported_root_rotations
- classical_and_exceptional_groups.spin_normalizer_comparison
- classical_and_exceptional_groups.spin_vector_action
- unitary_shimura.spin_family_differential
- classical_and_exceptional_groups.type_b_matrix_root_system
- unitary_shimura.type_b_original_cartan
- unitary_shimura.type_b_long_path_parity
- unitary_shimura.type_b_endpoint_center
- root_data.type_b_simple_root_lengths
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 5.1(2), p. 715, with proof on p. 716; Spin exceptional family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSpinPseudosphericalClasses
  declarations:
  - Langlands.RealCoveringGroups.exists_original_spin_pseudospherical_classes
verification:
  alignment: pending
generality:
  reviewed: false
  prompt: Does the Spin branch retain the original group, Borel, compact real form, connected nontrivial cover and genuine spectral classes while keeping the Clifford-model alignment explicit?
  verdict: The class count, global restrictions and identification with the even norm-one normalizer are verified on the original hypotheses.
---

# Exceptional genuine pseudospherical classes in the original Spin family

Let \(G\) be the original smooth affine geometrically connected real algebraic
group. Assume that it is split, geometrically almost simple and algebraically
simply connected. Retain the given geometric Borel, algebraic Cartan involution
with compact real form, and connected nontrivial double cover
\(p:E\to G(\mathbb R)\).

Let \(n\geq1\). On the original real coordinate space with index set
\(\operatorname{Fin}(2n+1)\sqcup\operatorname{Fin}(2n)\), let \(Q_n\)
be the existing weighted sum of squares with weights \(+1\) and \(-1\)
on the respective summands. Use the existing Mathlib \(\operatorname{Spin}(Q_n)\)
carrier, with topology inherited from the canonical module topology on its
original Clifford algebra. No alternative Spin group or atlas is introduced.
The family isomorphism is a topological group
isomorphism \(G(\mathbb R)\simeq\operatorname{Spin}(Q_n)\).

The
[[node:classical_and_exceptional_groups.spin_normalizer_comparison|finite Clifford comparison]]
identifies the product-generated Spin group with the even norm-one normalizer
on this quadratic space.

Define \(A\), \(K\), \(M\), and \(D=p^{-1}(M)\) from the original Borel
and involution. The normalized family is the actual family supplied by the
original compact-extension construction; pseudosphericity is its existing
spectral condition.

**Proposition.** There are exactly two isomorphism classes of
irreducible genuine pseudospherical finite-dimensional complex representations
of \(D\). The actual global center \(Z(E)\) lies in \(D\), and their central
characters have identical restrictions to \(Z(E)\).

**Proof of the Cartan type.** The
[[node:unitary_shimura.spin_family_differential|differential of the Spin vector action]]
identifies the Lie algebra with the standard split orthogonal matrix Lie
algebra. Its
[[node:classical_and_exceptional_groups.type_b_matrix_root_system|diagonal splitting Cartan]]
has type \(B\). The
[[node:unitary_shimura.type_b_original_cartan|compatible Cartan comparison]]
transports its root system to the splitting Cartan of the given Borel.
In type \(B\), the
[[node:root_data.type_b_simple_root_lengths|short simple root has even coroot pairings]]
with every root, so its projected endpoint acts trivially on the normalized
root generators.

For the finite Cartan calculation, it suffices to compare the coroot lattice
modulo twice that lattice with the original compact Cartan. The simple
coroots form an integral basis of the coroot lattice. Their evaluations at
$-1$ generate the compact Cartan because the normalized endpoints generate
its inverse image and each coroot is an integral combination of simple
coroots. The domain and codomain both have order $2^r$, where $r$ is the
split rank, since a split torus of rank $r$ has $2^r$ real points of order
dividing two. Thus the evaluation map is an isomorphism. In type $B_r$ this
identifies the class of a short coroot $2e_i$ with a nonidentity base
central element. The remaining comparison identifies the commutator
pairing with the parity pairing on the even-sum integer lattice. The
transport of short endpoints then supplies kernel exclusion, and the parity
radical gives the class count and common global restriction.

Equivalently, use the projected simple endpoints as coordinates over
$\mathbb F_2$. Order the simple roots with the short root last. The cover
commutator matrix on the $r-1$ long coordinates is the adjacency matrix
of a path. The short coordinate is in its radical. The global center
satisfies one additional equation, namely that the last long coordinate
vanishes, from the adjoint action on the short simple root space. This
equation forces every long coordinate to vanish by the
[[node:unitary_shimura.type_b_long_path_parity|type $B$ Cartan matrix calculation]].
These equations give the
[[node:unitary_shimura.type_b_endpoint_center|index of the projected short endpoint in the projected Cartan center]].

**Formalization status.** `OriginalSpinPseudosphericalClasses.lean` contains the
verified declarations `exists_original_pseudospherical_classes_of_typeB` and
`exists_original_spin_pseudospherical_classes`. The latter applies the class
count to the Clifford Spin group in signature \((2n+1,2n)\).

