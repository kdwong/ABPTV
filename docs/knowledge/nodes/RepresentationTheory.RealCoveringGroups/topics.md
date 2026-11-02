# ABPTV: proved results and remaining assertions

The entries below are grouped by their role in the proof. Within each group the order follows the principal dependencies. Independent assertions need not be proved in the displayed order; the dependency graph records the precise relations.

The current target is [[node:unitary_shimura.root_rotation_structure|existence, sign uniqueness, and periods of normalized root rotations]], from ABPTV (4.3), (4.6)--(4.7), and the paragraph preceding Remark 4.10. Its page organizes the proof by assertion and states the remaining obligations. It remains staged.

The theorem entries listed below have checked Lean proofs in their stated scopes. Definition entries are formalized. A conditional theorem retains the hypotheses specified in its entry.

## Group and Cartan definitions

- [[node:unitary_shimura.covering_subgroups|Central covers over subgroups]] — proved.
- [[node:unitary_shimura.cartan_involutions|Cartan involutions]] — formalized.
- [[node:unitary_shimura.cartan_decomposition|Cartan eigenspace decomposition, bracket relations, and Killing-form signs]] — proved.
- [[node:unitary_shimura.split_real_group_definition|Split simply connected almost-simple real algebraic groups]] — formalized.
- [[node:unitary_shimura.central_double_cover_definition|Topological and smooth central double covers]] — formalized.
- [[node:unitary_shimura.lie_group_differential|The actual differential and Cartan comparison]] — proved.
- [[node:unitary_shimura.cartan_fixed_differential|The actual fixed-subgroup and covering-preimage differential ranges]] — proved for the stated original subgroup Lie structures.
- [[node:unitary_shimura.notation|Split real groups, central covers, and Hermitian modules]] — formalized as conditional definitions; the separate structure-theorem goals remain unproved.

## Central characters: the finite case of Proposition 2.2

- [[node:unitary_shimura.central_cover_pairing|Commutator pairing]] — proved.
- [[node:unitary_shimura.central_character|Central character]] — formalized.
- [[node:unitary_shimura.central_character_representation|Associated one-dimensional representation]] — formalized.
- [[node:unitary_shimura.genuine_character_support|Character vanishing outside the center]] — proved.
- [[node:unitary_shimura.central_character_existence|Existence for a prescribed central character]] — proved.
- [[node:unitary_shimura.genuine_central_character_uniqueness|Uniqueness and dimension]] — proved.
- [[node:unitary_shimura.induced_central_character|Induced decomposition]] — proved.
- [[node:unitary_shimura.finite_central_character|The finite case of ABPTV Proposition 2.2]] — proved.

## Root rotations: construction, comparison, and periods

- [[node:unitary_shimura.normalized_root_homomorphisms|Normalized rank-one Lie homomorphisms]] — formalized.
- [[node:unitary_shimura.normalized_root_rotations|Normalized compact root rotations]] — formalized on supplied curves.
- [[node:unitary_shimura.one_parameter_subgroups|Existence and uniqueness of smooth one-parameter subgroups]] — proved.
- [[node:unitary_shimura.semisimple_root_normalization|Root homomorphism existence, canonical coroots, and sign uniqueness]] — proved in the stated semisimple Cartan setting.
- [[node:unitary_shimura.ambient_cartan_root_normalization|Normalized root homomorphisms from the original ambient Cartan]] — proved; the derived Cartan and its nonzero root are constructed by intersection and restriction.
- [[node:unitary_shimura.normalized_root_rotation_existence|Existence and uniqueness of normalized compact rotations]] — proved for the stated actual finite-kernel compact map.
- [[node:unitary_shimura.normalized_root_rotation_sign|Existence and sign uniqueness of normalized root rotations]] — proved under the stated derived-Cartan hypotheses; constructs both objects in the original covering subgroup, derives the differential range, and gives the exponential formula.
- [[node:unitary_shimura.lie_group_exponential|The actual Lie-group exponential and prescribed endpoints]] — formalized.
- [[node:unitary_shimura.rank_one_rotation_lift|The actual rank-one source rotation and its four-pi period]] — proved.
- [[node:unitary_shimura.sl2_iwasawa_coordinates|Iwasawa coordinates on the original matrix group]] — proved.
- [[node:unitary_shimura.sl2_lie_group|The smooth Lie-group structure on the original real special linear group]] — formalized.
- [[node:unitary_shimura.sl2_tangent_matrix|The actual tangent Lie algebra identification and rotation generator]] — proved, including preservation of the original tangent Lie bracket.
- [[node:unitary_shimura.connected_rank_one_rotation_period|The connected smooth rank-one double cover and its two-pi rotation]] — proved; the covering group, smooth structure, and locally diffeomorphic projection are constructed.
- [[node:unitary_shimura.rank_one_lie_integration|Universal integration and descent of rank-one Lie homomorphisms]] — proved; constructs the unique smooth map on the original universal cover, including for the constructed derived-Cartan root homomorphism. Descent to real SL2 remains equivalent to the stated two-pi condition.
- [[node:unitary_shimura.sl2_compact_generator_period|The two-pi identity in finite-dimensional rank-one representations]] — proved for every finite-dimensional complex representation, without a spectral or period hypothesis. The linear integration theorem applies it through a given faithful smooth representation.
- [[node:unitary_shimura.linear_rank_one_integration|Unique integration on the original real SL2 into a linear Lie group]] — proved for a given faithful smooth finite-dimensional representation; also constructs the normalized Lie and group maps under the stated actual derived-Cartan hypotheses.
- [[node:unitary_shimura.sl2_half_rotation_diagonal|Half-rotation and diagonal exponentials]] — proved for every finite-dimensional complex representation; identifies the actual represented image of minus the identity under the integrated rank-one map.
- [[node:unitary_shimura.affine_rank_one_integration|Integration on the original algebraic real-point group and its double cover]] — proved from every prescribed Lie homomorphism; constructs the faithful representation, smooth base map, actual covering lift and rotation periods.
- [[node:unitary_shimura.root_rotation_fixed_subgroup|Constructed root rotations in the original Cartan-fixed subgroup]] — proved under the explicit original ambient-Cartan and subgroup-Lie hypotheses, with integration, smooth lifted curves, periods, sign uniqueness and actual representation spectra.
- [[node:unitary_shimura.metaplectic_roots|Metaplecticity as smooth nonfactorization]] — formalized for the specified rank-one map.
- [[node:unitary_shimura.rank_one_cover_factorization|Lifting and factorization of rank-one homomorphisms]] — proved; the continuous lift is constructed from the given base homomorphism, and smooth conclusions retain explicit local-diffeomorphism hypotheses.
- [[node:unitary_shimura.rank_one_cover_endpoint|Prescribed endpoint comparison]] — proved from the stated curve or actual derivative comparisons.
- [[node:unitary_shimura.integrated_root_rotation_periods|Periods, squares, and spectra from the specified actual rank-one maps]] — proved.
- [[node:unitary_shimura.periodic_compact_spectrum|Integral and half-integral spectra from actual periods]] — proved.

## Representations, differentials, and compact types

- [[node:unitary_shimura.smooth_locally_finite|Smooth local finiteness and admissibility]] — formalized.
- [[node:unitary_shimura.harish_chandra_modules|Harish-Chandra modules]] — formalized.
- [[node:unitary_shimura.hermitian_harish_chandra_modules|Hermitian and unitarizable Harish-Chandra modules]] — formalized.
- [[node:unitary_shimura.invariant_hermitian_forms|Invariant Hermitian forms and unitarizability]] — formalized.
- [[node:unitary_shimura.compact_representation_differential|Actual representation differential and complexification]] — proved.
- [[node:unitary_shimura.compact_type_level|Spectral level on existing compact types]] — formalized.
- [[node:unitary_shimura.root_element_spectral_lemmas|Root-element spectral consequences]] — proved.
- [[node:unitary_shimura.pseudospherical_types|Pseudospherical, fine, and petite types]] — formalized on the specified normalized root family.

The [complete topic catalogue](../../staged/RepresentationTheory.RealCoveringGroups/topics.md) also includes the remaining proposed assertions.
