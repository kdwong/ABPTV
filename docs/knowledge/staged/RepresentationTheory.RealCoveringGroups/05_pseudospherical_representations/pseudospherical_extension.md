---
id: unitary_shimura.pseudospherical_extension
title: Extension of pseudospherical types to the compact group
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_root_rotation_construction
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.pseudospherical_types
- unitary_shimura.pseudospherical_rotation_differential
- unitary_shimura.pseudospherical_restriction_classes
- unitary_shimura.opposite_cocharacter_filtrations
- unitary_shimura.compact_rotation_generation
- unitary_shimura.compact_rotation_product_periods
- unitary_shimura.pseudospherical_endpoint_relations
- unitary_shimura.finite_representation_graph_integration
- unitary_shimura.pseudospherical_quarter_transport
- unitary_shimura.pseudospherical_conditional_compact_extension
- unitary_shimura.strongly_orthogonal_rotations
- unitary_shimura.self_centralizing_compact_root_span
- unitary_shimura.maximal_compact_rotation_subgroup
- unitary_shimura.radial_lie_exponential_differential
- unitary_shimura.compact_adjoint_invariant_form
- unitary_shimura.invariant_form_exponential_surjectivity
- unitary_shimura.central_kernel_in_exponential_subgroup
- unitary_shimura.compact_adjoint_conjugacy
- unitary_shimura.cartan_fixed_cover_rotation_kernel
- unitary_shimura.pseudospherical_cartan_compact_extension
- unitary_shimura.covering_cartan_endpoint_generation
- unitary_shimura.compact_cover_connectedness
- unitary_shimura.normalized_algebraic_root_family
- unitary_shimura.normalized_family_on_split_cartan
- unitary_shimura.pseudospherical_extension_on_split_cartan
- unitary_shimura.cocharacter_conjugation
- unitary_shimura.projected_cartan_sign_generation
- unitary_shimura.compact_positive_root_basis
- unitary_shimura.pseudospherical_linear_action
- unitary_shimura.pseudospherical_quarter_equivariance
- unitary_shimura.long_root_compact_adjoint
- unitary_shimura.bounded_root_compact_adjoint
- unitary_shimura.quartic_compact_adjoint
- unitary_shimura.g2_compact_root_string
- unitary_shimura.smooth_cover_product_factors
- unitary_shimura.pseudospherical_weyl_invariance
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, pp. 716-718
generality:
  reviewed: true
  prompt: Are all source restrictions retained, without claiming these geometric or analytic assertions follow from
    the spectral definitions?
  verdict: The original statement and its source proof discussion are retained; no Lean witness is supplied.
verification: {}
---

# Extension of pseudospherical types to the compact group

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Proposition 5.2](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 716-718. This is the paper's existence and uniqueness of the pseudospherical compact extension, with its restriction and multiplicity assertions.

**Proposition ([ABPTV, Proposition 5.2](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Suppose that $G$ is the split real form of a simple simply connected algebraic group and that $\widetilde G$ is its connected nontrivial double cover. Then every irreducible pseudospherical representation \(\widetilde\delta\) of \(\widetilde M\) extends to a unique irreducible pseudospherical representation \(\mu_0=\mu(\widetilde\delta)\) of \(\widetilde K\). Restriction and extension give mutually inverse bijections on isomorphism classes.

**Proof.** ABPTV treats the nongenuine case by its linear result [Lemma 4.19](https://doi.org/10.1090/S0894-0347-06-00530-3). Suppose that \(\widetilde\delta\) is genuine. On an eigenspace of \(\widetilde\delta(\widetilde m_\alpha)\) with eigenvalue \(1\), \(i\), or \(-i\), the operator \(d\mu_0(Z_\alpha)\) is forced to have eigenvalue \(0\), \(i/2\), or \(-i/2\), respectively. Indeed, exponentiation gives the specified eigenvalue of \(\widetilde m_\alpha\), and the level bound excludes every other logarithm. The elements \(Z_\alpha\), with one root chosen from each pair \(\{\alpha,-\alpha\}\), span \(\mathfrak k\). This proves uniqueness.

Existence requires that these operators respect the Lie brackets and have the required periods. ABPTV verifies the bracket relations by restriction to the root subgroups of types \(A_1\times A_1\), \(A_2\), \(B_2\), and \(G_2\), using the explicit compact representations in Tables 1 and 2. The proof on pp. 717-718 then constructs a maximal torus from strongly orthogonal roots. On its covering product of circles, the prescribed half-integral weights exponentiate; the representation of \(\widetilde M\) shows that the kernel of this product map acts trivially. The representation therefore descends to the maximal torus and integrates to \(\widetilde K\). These rank-two and period calculations are the existence argument, rather than consequences of the eigenvalue prescription alone. \(\square\)

**Formalization status.** Given a normalized family,
[[node:unitary_shimura.compact_rotation_generation|the generation theorem]]
identifies the subgroup generated by the rotations with the identity
component of \(\widetilde K\). When \(\widetilde K\) is connected and all
rotations have period \(4\pi\), the endpoint formula proves uniqueness on
a fixed representation space and shows that irreducible pseudospherical
compact representations restrict irreducibly and pseudospherically to
\(\widetilde M\). The
[[node:unitary_shimura.pseudospherical_restriction_classes|isomorphism-class theorem]]
shows that restriction is injective on classes and gives a bijection as
soon as compact extensions exist. The
[[node:unitary_shimura.smooth_cover_product_factors|lift of the Iwasawa factors]]
also gives connectedness of \(\widetilde K\) from continuous \(A^0NK\)
coordinates on \(G\) that are trivial in their first two entries on \(K\).
The [[node:unitary_shimura.compact_rotation_product_periods|period and descent theorems]]
reduce descent from the integrated graph to endpoint agreement on a compact
subgroup generated by commuting periodic rotations. If the rank-one
diagonal commutation identities hold and the inclusion of the projected
subgroup induces a surjection on fundamental groups, the graph projection
is injective. The
[[node:unitary_shimura.pseudospherical_endpoint_relations|endpoint relations]]
give the prescribed infinitesimal action on the simple-root rotations
when the compact Lie algebra has the Berman presentation on those
generators and the projected simple-root weights have the prescribed
signs. The [[node:unitary_shimura.finite_representation_graph_integration|integration of the graph]]
realizes this infinitesimal action on a connected covering group of
\(\widetilde K\). For the normalized semisimple family, the
[[node:unitary_shimura.pseudospherical_quarter_transport|quarter-rotation comparison]]
gives smooth lifts in that graph with period \(4\pi\), endpoint agreement,
and the level bound at every root. The
[[node:unitary_shimura.pseudospherical_conditional_compact_extension|compact extension theorem]]
then gives the smooth irreducible extension on the original compact group
under the stated infinitesimal, rotation, and Cartan generation hypotheses.
The [[node:unitary_shimura.strongly_orthogonal_rotations|strong orthogonality calculation]]
supplies the two commutation identities, and nonvanishing of the rank-one
Lie homomorphisms supplies the injectivity of their differentials. In the
nongenuine case, generation of the covering Cartan by the endpoints
forces the type to be trivial and gives the trivial compact extension.
The positive-root tangents form a basis, and the
[[node:unitary_shimura.pseudospherical_linear_action|prescribed linear action]]
has the prescribed endpoint operators on every root tangent. The
[[node:unitary_shimura.pseudospherical_quarter_equivariance|quarter-rotation identities]]
express the commutator with a metaplectic root operator through the
two opposite quarter adjoint actions. For an involutive endpoint the
root operator vanishes and the prescribed linear action is invariant
under the quarter adjoint action. The
[[node:unitary_shimura.long_root_compact_adjoint|maximal-length bracket comparison]]
identifies the commutator with the Lie bracket at each root of maximal
length. The [[node:unitary_shimura.bounded_root_compact_adjoint|comparison outside type G₂]]
proves the shorter-root bracket identities in the other irreducible types.
The [[node:unitary_shimura.g2_compact_root_string|four-term root-string argument]]
proves the shorter-root identities in type $G_2$. Thus, for normalized
semisimple data with an irreducible root system, the prescribed action is
a Lie algebra homomorphism. There is a unique smooth irreducible compact
extension under the stated fundamental-group and Cartan generation
hypotheses.
The [[node:unitary_shimura.self_centralizing_compact_root_span|centralizer theorem]]
constructs a finite strongly orthogonal family whose rotation tangents
span their common centralizer in the compact covering Lie algebra.
The [[node:unitary_shimura.maximal_compact_rotation_subgroup|maximal subgroup theorem]]
shows that the rotations generate a compact path-connected abelian
subgroup which is the identity component of its centralizer and is
maximal among connected abelian subgroups of \(\widetilde K\).
For normalized data with a Cartan involution, the
[[node:unitary_shimura.cartan_fixed_cover_rotation_kernel|kernel containment proposition]]
applies to the integrated graph. The diagonal tests and endpoint agreement
give descent to $\widetilde K$. The
[[node:unitary_shimura.pseudospherical_cartan_compact_extension|resulting extension theorem]]
therefore applies in every irreducible type when the lifted root endpoints
generate $\widetilde M$. The
[[node:unitary_shimura.covering_cartan_endpoint_generation|covering involution proposition]]
establishes that the lifted endpoints contain the covering kernel.
Consequently generation of the projected Cartan $M$ implies generation
of $\widetilde M$. Given the split Cartan subalgebra in the semisimple Lie
algebra and the smooth compact projection, the
[[node:unitary_shimura.normalized_algebraic_root_family|construction on the algebraic Cartan]]
supplies the normalized family, the smooth rank-one homomorphisms, and
cocharacters of the given Cartan with the Lie coroots as differentials. The
[[node:unitary_shimura.projected_cartan_sign_generation|sign generation theorem]]
gives generation when these cocharacters span the integral cocharacter
lattice. The
[[node:unitary_shimura.compact_cover_connectedness|polar retraction theorem]]
gives connectedness of $\widetilde K$ for the original connected cover
and an algebraic involution with compact real form. The
[[node:unitary_shimura.normalized_family_on_split_cartan|comparison on the original split Cartan]]
supplies the Lie structures and the normalized family from the given
algebraic split torus when its real points equal $B\cap\theta(B)$ and the
real Lie algebra is semisimple. Every algebraic coroot occurs among the
cocharacters of this family, and the normalized endpoints generate
$\widetilde M$. The
[[node:unitary_shimura.pseudospherical_extension_on_split_cartan|extension theorem on the original split Cartan]]
gives the unique compact extension and the restriction bijection when
the real Lie algebra is simple and the real Borel intersection is the
group of real points of the original split torus. It remains to derive
this simplicity from geometric almost-simplicity. The
[[node:unitary_shimura.opposite_cocharacter_filtrations|opposite-filtration intersection theorem]]
identifies \(B\cap\theta(B)\) with \(Z_G(\lambda(u))(\mathbb R)\)
when \(B=P_\lambda(\mathbb R)\) for a cocharacter of the stable split
torus. A regular split Cartan exponential has algebraic centralizer
equal to the original torus by the
[[node:unitary_shimura.cocharacter_conjugation|centralizer comparison]].
Identification of the filtration subgroup with the given geometric
Borel remains to be established.
