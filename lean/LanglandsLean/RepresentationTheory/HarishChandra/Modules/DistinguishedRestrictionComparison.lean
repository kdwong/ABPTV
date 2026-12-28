import LanglandsLean.RepresentationTheory.HarishChandra.Modules.SphericalSubquotientReparametrization

/-!
# Distinguished restriction with canonical target quotients

The target submodules and quotients carry its original generated action
algebra. The comparison quantifies over all original quotient representatives
and records both the compact and infinitesimal intertwining identities.
Surjective compact pullback also proves existence of the target distinguished
spherical constituent without changing its submodules or quotient maps.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Multiplicity one of the trivial type supplies both a nonzero intertwiner
and a nonzero invariant vector.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_type_and_fixed_vector_of_trivial_multiplicity_one
    {H Z : Type*} [Group H] [AddCommGroup Z] [Module ℂ Z]
    (π : Representation ℂ H Z)
    (hmult : Module.finrank ℂ ((Representation.trivial ℂ H ℂ).IntertwiningMap π) = 1) :
    ∃ f : (Representation.trivial ℂ H ℂ).IntertwiningMap π,
      f ≠ 0 ∧ ∃ w : π.invariants, w ≠ 0 := by
  let F := (Representation.trivial ℂ H ℂ).IntertwiningMap π
  let typeNontrivial : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hmult]; decide)
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  have hfix : Module.finrank ℂ π.invariants = 1 :=
    (finrank_invariants_eq_finrank_intertwiningMap_trivial π).trans hmult
  let fixedNontrivial : Nontrivial π.invariants :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hfix]; decide)
  obtain ⟨w, hw⟩ := exists_ne (0 : π.invariants)
  exact ⟨f, hf, w, hw⟩

section Comparison

variable {K K' g h V W U : Type*} [Group K] [Group K']
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (H : Subgroup K) (π : Representation ℂ K' W) (τ : h →ₗ⁅ℂ⁆ Module.End ℂ W)
  (q : H →* K') (t : g →ₗ⁅ℂ⁆ h) (μ : Representation ℂ K U)

attribute [local instance] jointActionSubmoduleAddCommGroup

local notation "A" => jointActionAlgebra ρ σ
local notation "B" => jointActionAlgebra π τ
local notation "κ" => jointActionCompactHom ρ σ
local notation "κ'" => jointActionCompactHom π τ

/-- Every prescribed-type original source quotient restricts to every
spherical original quotient for the canonical target generated algebra.
The two generator identifications are the prescribed compact and Lie maps.

Blueprint: harish_chandra.joint_actions, unitary_shimura.linear_pseudospherical_criteria
-/
def HasDistinguishedSubquotientRestrictionComparison : Prop :=
  ∀ (Q : Submodule A V) (N : Submodule A Q) (_hQ : IsSimpleModule A (Q ⧸ N))
    (f : μ.IntertwiningMap (algebraActionRepresentation κ (Q ⧸ N))) (_hf : f ≠ 0)
    (Q₀ : Submodule B W) (N₀ : Submodule B Q₀) (_hQ₀ : IsSimpleModule B (Q₀ ⧸ N₀))
    (w : Representation.invariants (algebraActionRepresentation κ' (Q₀ ⧸ N₀))) (_hw : w ≠ 0),
    ∃ e : Representation.Equiv ((algebraActionRepresentation κ (Q ⧸ N)).comp H.subtype)
        ((algebraActionRepresentation κ' (Q₀ ⧸ N₀)).comp q),
      ∀ (X : g) (v : Q ⧸ N), e (jointActionModuleLieHom ρ σ (Q ⧸ N) X v) =
        jointActionModuleLieHom π τ (Q₀ ⧸ N₀) (t X) (e v)

set_option maxHeartbeats 2600000 in
/-- The ambient surjective intertwining equivalence gives the full
quantified comparison with the original canonical target quotients.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedSubquotientRestrictionComparison_of_surjective_restriction_equiv
    [H.Normal] [H.FiniteIndex] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace C] {I : ModelWithCorners ℝ E C}
    [TopologicalSpace K] [ChartedSpace C H]
    [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
    (hq : Function.Surjective q) (ht : Function.Surjective t)
    (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (eV : Representation.Equiv (ρ.comp H.subtype) (π.comp q))
    (heV : ∀ X v, eV (σ X v) = τ (t X) (eV v))
    (hρ : IsSmoothLocallyFinite (I := I) (ρ.comp H.subtype))
    (hdim : Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) = 1)
    (hμ : ∀ (k : H) u, μ k u = u) :
    HasDistinguishedSubquotientRestrictionComparison ρ σ H π τ q t μ := by
  intro S T hS f hf P N hP wP hwP
  have hD := hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one
    (ρ.comp H.subtype) σ hρ hdim
  obtain ⟨P₀, N₀, hP₀, hmult₀, _⟩ := id hD
  let κ₀ := jointActionCompactHom (ρ.comp H.subtype) σ
  obtain ⟨_, _, w₀, hw₀⟩ :=
    exists_type_and_fixed_vector_of_trivial_multiplicity_one
      (algebraActionRepresentation κ₀ (P₀ ⧸ N₀)) hmult₀
  obtain ⟨e₁, he₁⟩ := exists_equiv_spherical_subquotient_restriction ρ σ H adj hcov hρ hdim
    μ hμ S T hS f hf P₀ N₀ hP₀ w₀ hw₀
  obtain ⟨e₂, he₂⟩ := exists_equiv_spherical_subquotients_of_surjective_comparison
    (ρ.comp H.subtype) σ π τ q hq t ht eV heV hD P₀ N₀ hP₀ w₀ hw₀ P N hP wP hwP
  refine ⟨e₁.trans e₂, fun X v ↦ ?_⟩
  change e₂ (e₁ (jointActionModuleLieHom ρ σ (S ⧸ T) X v)) =
    jointActionModuleLieHom π τ (P ⧸ N) (t X) (e₂ (e₁ v))
  rw [he₁, he₂]

end Comparison

section Existence

variable {K K' h W : Type*} [Group K] [Group K'] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup W] [Module ℂ W]

/-- Surjective compact pullback leaves the original invariant submodule
unchanged, as a submodule of the same original vector space.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem invariants_comp_eq_of_surjective (π : Representation ℂ K' W)
    (q : K →* K') (hq : Function.Surjective q) :
    Representation.invariants (π.comp q) = π.invariants := by
  ext w
  change (∀ k : K, π (q k) w = w) ↔ ∀ k : K', π k w = w
  constructor
  · intro hw k
    obtain ⟨k', rfl⟩ := hq k
    exact hw k'
  · exact fun hw k ↦ hw (q k)

attribute [local instance] jointActionSubmoduleAddCommGroup

set_option maxHeartbeats 1800000 in
/-- A smooth locally finite surjective compact pullback with one-dimensional
fixed space gives the distinguished spherical constituent for the original
canonical target algebra, including existence and uniqueness of its quotients.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedJointTypeSubquotient_trivial_of_surjective_comp
    [Module ℝ W] [IsScalarTower ℝ ℂ W]
    {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace C] {I : ModelWithCorners ℝ E C}
    [TopologicalSpace K] [ChartedSpace C K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (π : Representation ℂ K' W) (τ : h →ₗ⁅ℂ⁆ Module.End ℂ W)
    (q : K →* K') (hq : Function.Surjective q)
    (hπ : IsSmoothLocallyFinite (I := I) (π.comp q))
    (hdim : Module.finrank ℂ (Representation.invariants (π.comp q)) = 1) :
    HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K' ℂ) π τ := by
  let κ := jointActionCompactHom π τ
  let κq := κ.comp q
  let μ := Representation.trivial ℂ K ℂ
  have hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ ℂ) μ :=
    (isSmoothFiniteRepresentation_iff_contMDiff _ μ (LinearEquiv.refl ℂ ℂ)).mpr
      (fun v ↦ contMDiff_const)
  have hπ' : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κq W) := hπ
  have hdim' : Module.finrank ℂ (μ.IntertwiningMap (algebraActionRepresentation κq W)) = 1 :=
    (finrank_invariants_eq_finrank_intertwiningMap_trivial (π.comp q)).symm.trans hdim
  obtain ⟨P, N, hP, hmult, huniq⟩ :=
    hasDistinguishedTypeSubquotient_of_finrank_eq_one κq hμ hπ' hdim'
  let πQ := algebraActionRepresentation κ (P ⧸ N)
  have hfix : Module.finrank ℂ (Representation.invariants (πQ.comp q)) = 1 :=
    (finrank_invariants_eq_finrank_intertwiningMap_trivial (πQ.comp q)).trans hmult
  rw [invariants_comp_eq_of_surjective πQ q hq] at hfix
  have hmult' : Module.finrank ℂ
      ((Representation.trivial ℂ K' ℂ).IntertwiningMap πQ) = 1 :=
    (finrank_invariants_eq_finrank_intertwiningMap_trivial πQ).symm.trans hfix
  refine ⟨P, N, hP, hmult', ?_⟩
  intro S T hS f hf
  let f' : μ.IntertwiningMap (algebraActionRepresentation κq (S ⧸ T)) :=
    ⟨f.toLinearMap, fun k ↦ LinearMap.ext fun z ↦ f.isIntertwining _ _ (q k) z⟩
  have hf' : f' ≠ 0 := by
    intro hz
    apply hf
    apply DFunLike.ext
    intro z
    exact DFunLike.congr_fun hz z
  exact huniq S T hS f' hf'

end Existence

end Langlands.RealCoveringGroups
