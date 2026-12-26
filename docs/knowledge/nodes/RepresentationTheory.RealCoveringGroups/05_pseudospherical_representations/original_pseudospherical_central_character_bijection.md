---
id: unitary_shimura.original_pseudospherical_central_character_bijection
title: Original nonexceptional global-central-character bijection
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_extension
- unitary_shimura.real_lie_simplicity
- unitary_shimura.borel_cartan_comparison
- unitary_shimura.algebraic_imaginary_centralizer
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.pseudospherical_types
- unitary_shimura.finite_central_character
- unitary_shimura.pseudospherical_class_count
- unitary_shimura.original_compact_cartan_contains_center
- unitary_shimura.pseudospherical_global_center_all_metaplectic
- unitary_shimura.f4_pseudospherical_center_complement
- unitary_shimura.odd_type_c_pseudospherical_center_complement
- unitary_shimura.original_pseudospherical_central_character_bijection_by_type
- classical_and_exceptional_groups.spin_normalizer_comparison
- classical_and_exceptional_groups.spin_path_connected
- classical_and_exceptional_groups.spin_clifford_closure
- classical_and_exceptional_groups.type_b_matrix_killing
- unitary_shimura.symplectic_matrix_killing
- unitary_shimura.algebraic_adjoint_graph
- unitary_shimura.algebraic_adjoint_differential
- unitary_shimura.geometric_center_split_cartan
- unitary_shimura.geometric_center_root_characters
- unitary_shimura.geometric_center_cartan_bound
- unitary_shimura.algebraic_isogeny_center
- root_data.cartan_determinant_index
- unitary_shimura.symplectic_algebraic_isogeny
- unitary_shimura.original_symplectic_exclusion
- unitary_shimura.original_spin_exclusion
- unitary_shimura.original_split_cartan_type
- classical_and_exceptional_groups.split_unit_quadrics
- classical_and_exceptional_groups.symplectic_affine_chart
- classical_and_exceptional_groups.symplectic_diagonal_torus
- classical_and_exceptional_groups.symplectic_scheme_connected
- classical_and_exceptional_groups.symplectic_scheme_real_points
- classical_and_exceptional_groups.symplectic_scheme_smooth
- unitary_shimura.symplectic_geometric_maximal_torus
- classical_and_exceptional_groups.symplectic_scheme_tangent_matrices
- unitary_shimura.symplectic_algebraic_root_weights
- unitary_shimura.symplectic_real_tangent_matrices
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 5.1(1), pp. 715-716; Proposition 5.6(4), pp. 718-719
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalCentralCharacters
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalCentralCharactersForFamily
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter
  declarations:
  - Langlands.RealCoveringGroups.exists_original_pseudospherical_global_central_character_bijection
  - Langlands.RealCoveringGroups.HasNonexceptionalPseudosphericalCenter
  - Langlands.RealCoveringGroups.exists_original_central_character_bijection_for_normalizedRootFamily
  - Langlands.RealCoveringGroups.center_le_splitTorus_points_of_regularCartan
  - Langlands.RealCoveringGroups.splitTorus_exp_eq_one_of_mem_center
  - Langlands.RealCoveringGroups.center_le_compactCartanIntersection_of_faithful_lie
verification:
  alignment: pending
generality:
  reviewed: false
  prompt: Are all split spin groups of rank at least two and all even-rank split symplectic groups excluded?
  verdict: The named comparisons and both exclusions are verified for the original group. The Spin exclusion includes both parities starting at rank two.
---

# Original nonexceptional global-central-character bijection

Retain the original Section 5 split algebraically simply connected almost-simple
real algebraic group, geometric Borel, algebraic involution with compact real
form, and connected nontrivial double cover \(p:E\to G(\mathbb R)\).
Assume that \(G(\mathbb R)\) is isomorphic to neither
\(\operatorname{Sp}(4n,\mathbb R)\) for \(n\geq1\) nor
\(\operatorname{Spin}(r+1,r)\) for \(r\geq2\).
The formal exclusions use actual topological group isomorphisms with the
existing standard matrix and Clifford groups. The symplectic parameter
$\mathrm{Fin}(2n)$ indexes each of the two blocks of the standard form,
so the underlying matrices have size $4n$. The Clifford Spin group
has the [[node:classical_and_exceptional_groups.spin_normalizer_comparison|even norm-one normalizer description]].

**Corrected assertion.** Restriction gives a canonical bijection
from irreducible genuine spectral-pseudospherical representations of the
original covering Cartan \(D=p^{-1}(M)\), modulo isomorphism, to genuine
characters of \(Z(E)\).

**Counterexample to the printed assertion.** The printed exclusion of
the even-rank split spin groups leaves \(\operatorname{Spin}(4,3)\).
In this group the
short-root endpoint is a global central involution with nonidentity
projection. By the argument in [[result:5.1]], the genuine character
taking the value \(-1\) on this involution is omitted. The additional
exclusion is \(\operatorname{Spin}(2n,2n-1)\) for \(n\geq2\).

The bijection is formulated on the isomorphism classes of the full
subcategory of finite-dimensional representations. It uses
the literal inclusion \(j:Z(E)\to Z(D)\) and specifies, for every
representative \(\delta\), central element \(z\), and vector \(v\),
\[
\delta(j(z))v=e([\delta])(z)v.
\]
Genuineness means that the displayed character is minus one on the original
nontrivial kernel involution. It is not an alternative definition of the
representation classes.

The [[node:unitary_shimura.original_compact_cartan_contains_center|base center lies in the original compact Cartan]].
Projecting the covering center gives the containment $Z(E)\subseteq D$,
and restriction along the resulting inclusion preserves genuineness.
If [[node:unitary_shimura.pseudospherical_global_center_all_metaplectic|all the normalized rank-one maps are metaplectic]],
central restriction is bijective. The corresponding bijections for
[[node:unitary_shimura.f4_pseudospherical_center_complement|type $F_4$]]
and [[node:unitary_shimura.odd_type_c_pseudospherical_center_complement|odd symplectic rank]]
follow from the short-root endpoint complements. These cases give the
[[node:unitary_shimura.original_pseudospherical_central_character_bijection_by_type|bijection under the corrected Dynkin-type hypotheses]].
Part (4) of [[result:5.6]] and [[result:11.1]] use the corrected
restriction bijection.

The [[node:classical_and_exceptional_groups.type_b_matrix_killing|type B Lie algebra comparison]]
identifies the original real Lie algebra in type $B_r$ with the standard
split odd orthogonal matrix algebra.

The [[node:unitary_shimura.symplectic_matrix_killing|type C Lie algebra comparison]]
identifies the original real Lie algebra in type $C_r$ with the standard
symplectic matrix algebra and carries the given splitting Cartan onto
the diagonal Cartan.

The
[[node:classical_and_exceptional_groups.symplectic_scheme_real_points|real-point comparison for the affine symplectic group]]
identifies the symplectic scheme's real points with the named matrix
group, including its topology. The
[[node:classical_and_exceptional_groups.symplectic_affine_chart|affine chart at the identity]]
proves smoothness over the base on the open subset where the upper-left
block is invertible. Translation and descent give
[[node:classical_and_exceptional_groups.symplectic_scheme_smooth|smoothness of the full symplectic scheme over a field]].
The symplectic scheme is also
[[node:classical_and_exceptional_groups.symplectic_scheme_connected|geometrically connected]],
by translation of the block open.
Its
[[node:classical_and_exceptional_groups.symplectic_diagonal_torus|closed diagonal split torus]]
is [[node:unitary_shimura.symplectic_geometric_maximal_torus|geometrically maximal]].
The [[node:classical_and_exceptional_groups.symplectic_scheme_tangent_matrices|infinitesimal point comparison]]
identifies the tangent matrices and the adjoint action on them.
The [[node:unitary_shimura.symplectic_algebraic_root_weights|nonzero monomial weights]]
are precisely the differences of the signed defining weights at distinct positions.
The [[node:unitary_shimura.symplectic_real_tangent_matrices|real tangent comparison]]
identifies the ordinary real tangent vectors with these infinitesimal matrices.

For two smooth affine real algebraic groups with isomorphic real
tangent Lie algebras, the
[[node:unitary_shimura.algebraic_adjoint_graph|algebraic graph construction]]
gives the closure in their actual product and establishes the
adjoint intertwining identity there. If the target Lie algebra has
zero center, both projection differentials are bijective and both
projections are étale. For geometrically connected targets, both
projections are central isogenies. Algebraic simple connectedness of
the original group makes its projection an isomorphism and gives
an étale central isogeny from the original group to the comparison
group.

In type $C_r$ the comparison already gives an étale central isogeny
onto the standard symplectic group scheme. Its complex point group
has center of order two. For the original group, the center on
complex points factors through the original split torus by the
regular split Cartan centralizer theorem. The isogeny is an isomorphism
if the original center on complex points is finite of order at most two,
by the [[node:unitary_shimura.algebraic_isogeny_center|comparison of complex centers]].
The resulting isomorphism on real points gives the named symplectic
exclusion. Each algebraic root character
[[node:unitary_shimura.geometric_center_root_characters|takes the value one]]
on those torus points. The
[[node:unitary_shimura.geometric_center_cartan_bound|Cartan determinant bounds the order of the center]]
for the original torus when its root characters and coroot
cocharacters are identified by their differentials. The standard
type $C_r$ Cartan determinant equals two. The
[[node:unitary_shimura.original_symplectic_exclusion|named symplectic comparison]]
supplies those characters and cocharacters from the original compatible
torus. When the common Cartan type is $C_{2n}$, the comparison with
$\operatorname{Sp}(4n,\mathbb R)$ contradicts the corresponding
exclusion. The
[[node:unitary_shimura.original_split_cartan_type|Cartan type is common to the splitting Cartans negated by the involution]].
The case analysis uses this common type. In type $B_r$ the
[[node:classical_and_exceptional_groups.spin_path_connected|real Clifford Spin group of signature $(r+1,r)$ is path connected]]
for $r\geq2$. Its
[[node:classical_and_exceptional_groups.spin_clifford_closure|left multiplication representation has smooth, geometrically connected algebraic closure]].
The [[node:unitary_shimura.original_spin_exclusion|named Spin comparison]]
identifies the original group with $\operatorname{Spin}(r+1,r)$
by the tangent Lie algebra comparison and the complex center bound.
Consequently the named exclusions eliminate every type $B_r$ and
every even-rank type $C_r$ in the common Cartan classification.

For any prescribed normalized family on the same original Borel,
the pseudospherical Cartan types are the same as for the family
used in the proof. This follows from the
[[node:unitary_shimura.normalized_root_rotation_sign|normalized-family comparison]].
The resulting equality of object properties identifies the two
isomorphism-class quotients. Under this identification the restriction
bijection has the same scalar formula on each representative, since
both inclusions into the covered Cartan send each central element to itself.
