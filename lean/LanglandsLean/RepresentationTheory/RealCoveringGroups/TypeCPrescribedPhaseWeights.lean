import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCZeroPhaseMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSphericalPhaseWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactPhaseDimension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCActualCompactLieComplexification

/-! # Phase weights for the prescribed type C root family -/

noncomputable section

open Matrix LieAlgebra LieModule Module
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff BigOperators

namespace Langlands.RealCoveringGroups

variable {n : ℕ}
local notation "J" => Fin n
local notation "R" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ
local notation "KC" => symplecticOrthogonalSubgroup J
local notation "A" => symplecticDiagonalMatrixSubgroup J

variable {EG HG G EK HK K EC HC : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace HC ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "𝔤" => GroupLieAlgebra IG G

local instance : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

omit [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))] in
private theorem phaseLevel_reverse
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (c : ℝ → KC) (hc : ContMDiff 𝓘(ℝ, ℝ) IC ∞ c) (h0 : c 0 = 1)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator c h0)).HasEigenvalue z → ‖z‖ ≤ 2) :
    ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (fun t ↦ c (-t)) (by simpa using h0))).HasEigenvalue z → ‖z‖ ≤ 2 := by
  intro z hz
  rw [rootCompactGenerator_reverse c hc h0, imaginaryFiniteRepresentationDifferential_neg] at hz
  simpa only [norm_neg] using hl (-z) (Module.End.hasEigenvalue_neg_iff.mp hz)

omit [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))] in
private theorem smooth_level_of_phase_orientation
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (c d : ℝ → KC) (hc : ContMDiff 𝓘(ℝ, ℝ) IC ∞ c) (h0 : c 0 = 1)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator c h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (h : d = c ∨ d = fun t ↦ c (-t)) :
    ∃ hd0 : d 0 = 1, ContMDiff 𝓘(ℝ, ℝ) IC ∞ d ∧ ∀ z,
      (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator d hd0)).HasEigenvalue z → ‖z‖ ≤ 2 := by
  rcases h with rfl | rfl
  · exact ⟨h0, hc, hl⟩
  · exact ⟨by simpa using h0, hc.comp contDiff_neg.contMDiff,
      phaseLevel_reverse hV ρ hρ c hc h0 hl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
omit [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))] [BoundarylessManifold IG G] [T2Space G] in
/-- The prescribed type C root family supplies smooth coordinate phases and
short difference rotations satisfying the level-two bounds.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem exists_typeC_phaseCurves_of_prescribed_level_two_of_matrix_exponential
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2) :
    (∀ i : J, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (typeCCompactCoordinatePhase i)) ∧
    (∀ (i : J) z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (typeCCompactCoordinatePhase i)
        (typeCCompactCoordinatePhase_zero i))).HasEigenvalue z → ‖z‖ ≤ 2) ∧
    ∃ c : ∀ i j : J, i ≠ j → ℝ → KC,
      ∃ hc0 : ∀ i j hij, c i j hij 0 = 1,
        (∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (c i j hij)) ∧
        (∀ i j hij t, (c i j hij t).val =
          symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t)) ∧
        ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
          (rootCompactGenerator (c i j hij) (hc0 i j hij))).HasEigenvalue z → ‖z‖ ≤ 2 := by
  let P := IsKilling.rootSystem a
  obtain ⟨u, hu, hroots⟩ := exists_rootSetC_of_symplecticLieEquiv a d hd
  have hlong (i : J) : (2 : ℝ) • u i ∈ Set.range P.root := by
    rw [hroots]
    exact Or.inl ⟨i, 1, Or.inl rfl, by rw [mul_one]⟩
  have hshort (i j : J) (hij : i ≠ j) : u i - u j ∈ Set.range P.root := by
    rw [hroots]
    exact Or.inr ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
  have hexp (α : a.root) (p q : J ⊕ J) (hpq : p ≠ q)
      (hα : ∀ H : a, α.1 H =
        symplecticDiagonalCoordinate (fun i ↦ (d H : R) (.inl i) (.inl i)) p -
        symplecticDiagonalCoordinate (fun i ↦ (d H : R) (.inl i) (.inl i)) q) :=
    typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential b d a (fun H hH ↦ (hd H).mp hH)
      θ hθ hθi hneg α (φ α) (hφ α) (η α) (hη α) p q hpq hα
  have hb (i : J) :
      ∃ h : typeCCompactCoordinatePhase i 0 = 1,
        ContMDiff 𝓘(ℝ, ℝ) IC ∞ (typeCCompactCoordinatePhase i) ∧ ∀ z,
          (imaginaryFiniteRepresentationDifferential hV ρ hρ
            (rootCompactGenerator (typeCCompactCoordinatePhase i) h)).HasEigenvalue z → ‖z‖ ≤ 2 := by
    obtain ⟨α, hα⟩ := hlong i
    have hα' (H : a) : α.1 H = (d H : R) (.inl i) (.inl i) - (-(d H : R) (.inl i) (.inl i)) := by
      change P.root α H = _
      rw [hα, LinearMap.smul_apply, smul_eq_mul, hu]
      ring
    refine smooth_level_of_phase_orientation hV ρ hρ (η α) _ (hs α) (h0 α) (hl.2 α) ?_
    rcases hexp α (.inl i) (.inr i) (by simp) hα' with he | he
    · right
      funext t
      apply Subtype.ext
      apply Subtype.ext
      change (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i t)) : R) = _
      simpa only [neg_neg] using (symplecticCoordinateRotation_single_eq_exp i (-t)).trans
        (he (-t)).symm
    · left
      funext t
      apply Subtype.ext
      apply Subtype.ext
      change (symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i t)) : R) = _
      simpa only [neg_neg] using (symplecticCoordinateRotation_single_eq_exp i (-t)).trans (he t).symm
  have ha (i j : J) (hij : i ≠ j) : ∃ c : ℝ → KC, ∃ hc0 : c 0 = 1,
      ContMDiff 𝓘(ℝ, ℝ) IC ∞ c ∧
      (∀ t, (c t).val = symplecticBlockInclusion (symplecticPairEquiv i j hij)
        (symplecticPlaneRotation t)) ∧ ∀ z,
        (imaginaryFiniteRepresentationDifferential hV ρ hρ
          (rootCompactGenerator c hc0)).HasEigenvalue z → ‖z‖ ≤ 2 := by
    obtain ⟨α, hα⟩ := hshort i j hij
    have hα' (H : a) : α.1 H = (d H : R) (.inl i) (.inl i) - (d H : R) (.inl j) (.inl j) := by
      change P.root α H = _
      rw [hα, LinearMap.sub_apply, hu, hu]
    have hstandard (t : ℝ) := symplecticPlaneRotation_eq_exp (symplecticPairEquiv i j hij) t
    simp only [symplecticPairEquiv_zero, symplecticPairEquiv_one] at hstandard
    rcases hexp α (.inl i) (.inl j) (fun h ↦ hij (Sum.inl.inj h)) hα' with he | he
    · exact ⟨η α, h0 α, hs α, fun t ↦ Subtype.ext ((he t).trans (hstandard t).symm), hl.2 α⟩
    · refine ⟨fun t ↦ η α (-t), by simpa using h0 α, (hs α).comp contDiff_neg.contMDiff,
        fun t ↦ Subtype.ext ?_, phaseLevel_reverse hV ρ hρ (η α) (hs α) (h0 α) (hl.2 α)⟩
      have h := he (-t)
      rw [neg_neg] at h
      exact h.trans (hstandard t).symm
  choose c hc0 hcs hc hcl using ha
  exact ⟨fun i ↦ (hb i).choose_spec.1, fun i ↦ (hb i).choose_spec.2, c, hc0, hcs, hc, hcl⟩

set_option backward.isDefEq.respectTransparency false in
omit [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup (Fin n))] in
/-- The prescribed type C root family supplies smooth coordinate phases and
short difference rotations satisfying the level-two bounds.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem exists_typeC_phaseCurves_of_prescribed_level_two
    (b : K →* G) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : R) =
      NormedSpace.exp (t • (d X : R)))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K)
    (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) b (φ α) (γ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val = e (b (γ α t)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2) :
    (∀ i : J, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (typeCCompactCoordinatePhase i)) ∧
    (∀ (i : J) z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (typeCCompactCoordinatePhase i)
        (typeCCompactCoordinatePhase_zero i))).HasEigenvalue z → ‖z‖ ≤ 2) ∧
    ∃ c : ∀ i j : J, i ≠ j → ℝ → KC,
      ∃ hc0 : ∀ i j hij, c i j hij 0 = 1,
        (∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (c i j hij)) ∧
        (∀ i j hij t, (c i j hij t).val =
          symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t)) ∧
        ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
          (rootCompactGenerator (c i j hij) (hc0 i j hij))).HasEigenvalue z → ‖z‖ ≤ 2 := by
  apply exists_typeC_phaseCurves_of_prescribed_level_two_of_matrix_exponential
    b d a hd θ hθ hθi hneg φ hφ η ?_ hs h0 hV ρ hρ hl
  intro α t
  rw [hη]
  exact typeCPrescribedRootRotation_matrix_exponential b (hφ α).1 e d hde (φ α) (γ α) (hr α) t

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The diagonal compact Cartan fixed space for the prescribed type C root family
has only the joint phase weights with entries in $\{-2,0,2\}$ and differences
of absolute value at most two.

Blueprint: unitary_shimura.type_c_spherical_phase_weights
-/
theorem typeC_prescribed_spherical_fixed_eq_iSup_phaseWeights_of_level_two
    (b : K →* G) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : R) =
      NormedSpace.exp (t • (d X : R)))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K)
    (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) b (φ α) (γ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val = e (b (γ α t)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V)
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2) :
    let M := A ⊓ KC
    let ρM := ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ KC))
    let D (i : J) := finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (typeCCompactCoordinatePhase i) (typeCCompactCoordinatePhase_zero i))
    Representation.invariants ρM =
      ⨆ m : {m : J → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧ ∀ i j, |m i - m j| ≤ 2},
        ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ)) := by
  obtain ⟨hbs, hbl, c, hc0, hcs, hc, hcl⟩ :=
    exists_typeC_phaseCurves_of_prescribed_level_two b e d hde a hd θ hθ hθi hneg φ hφ γ hr η hη hs h0 hV ρ hρ hl
  exact typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two hV ρ hρ hbs hbl c hcs hc0 hc hcl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- For the prescribed type C root family, a bounded even phase weight of
nonzero total weight implies irreducibility of the spherical multiplicity
representation.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_prescribed_sphericalMultiplicity_irreducible_of_phaseSum_ne_zero
    [IC.Boundaryless] [FiniteDimensional ℝ EC] [T2Space ↥(symplecticOrthogonalSubgroup J)]
    [ConnectedSpace ↥(symplecticOrthogonalSubgroup J)]
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : R) =
      NormedSpace.exp (t • (d X : R)))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K)
    (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) b (φ α) (γ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val = e (b (γ α t)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2)
    (m : J → ℤ) (hm : ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2)
    (hdm : ∀ i j, |m i - m j| ≤ 2) (ht : ∑ i, m i ≠ 0)
    (v : V) (hv : v ≠ 0) (hvweight : ∀ i, finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (typeCCompactCoordinatePhase i) (typeCCompactCoordinatePhase_zero i))
      v = (-Complex.I * (m i : ℂ)) • v) :
    Representation.IsIrreducible
      (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A KC)) := by
  obtain ⟨hbs, hbl, c, hc0, hcs, hc, hcl⟩ :=
    exists_typeC_phaseCurves_of_prescribed_level_two b e d hde a hd θ hθ hθi hneg φ hφ γ hr η hη hs h0 hV ρ hρ hl
  let : CompleteSpace EC := FiniteDimensional.complete ℝ EC
  obtain ⟨f, hf⟩ := exists_typeC_actualCompactLieComplexification hEntry hbs c hcs hc0 hc
  exact typeC_sphericalMultiplicity_irreducible_of_phaseSum_ne_zero hV ρ hρ f hf hbs hbl c hcs hc0
    hc hcl m hm hdm ht v hv hvweight

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- For the prescribed type C root family, every irreducible smooth
level-two compact representation with a nonzero spherical fixed space
has irreducible spherical Weyl multiplicity.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_prescribed_sphericalMultiplicity_irreducible_of_matrix_exponential
    [IC.Boundaryless] [FiniteDimensional ℝ EC] [T2Space ↥(symplecticOrthogonalSubgroup J)]
    [ConnectedSpace ↥(symplecticOrthogonalSubgroup J)] [CompactSpace ↥(symplecticOrthogonalSubgroup J)]
    [IsTopologicalGroup ↥(symplecticOrthogonalSubgroup J)]
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2)
    (hfixed : Representation.invariants
      (ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ KC ≤ KC))) ≠ ⊥) :
    Representation.IsIrreducible
      (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A KC)) := by
  obtain ⟨hbs, hbl, c, hc0, hcs, hc, hcl⟩ :=
    exists_typeC_phaseCurves_of_prescribed_level_two_of_matrix_exponential
      b d a hd θ hθ hθi hneg φ hφ η hη hs h0 hV ρ hρ hl
  let : CompleteSpace EC := FiniteDimensional.complete ℝ EC
  obtain ⟨f, hf⟩ := exists_typeC_actualCompactLieComplexification hEntry hbs c hcs hc0 hc
  have hspan := typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two hV ρ hρ hbs hbl c hcs hc0 hc hcl
  dsimp only at hspan
  rw [hspan] at hfixed
  have hex : ∃ (m : {m : J → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧
      ∀ i j, |m i - m j| ≤ 2}), ∃ v : V, v ≠ 0 ∧ ∀ i,
      finiteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (typeCCompactCoordinatePhase i) (typeCCompactCoordinatePhase_zero i)) v =
          (-Complex.I * (m.val i : ℂ)) • v := by
    by_contra! h
    apply hfixed
    apply eq_bot_iff.mpr
    apply iSup_le
    intro m v hv
    rw [Submodule.mem_bot]
    by_contra hv0
    obtain ⟨i, hi⟩ := h m v hv0
    exact hi (Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i))
  obtain ⟨m,v,hv,hw⟩ := hex
  by_cases ht : ∑ i, m.val i = 0
  · have hm := typeC_boundedEvenPhaseWeight_eq_zero_of_sum_eq_zero m.val m.property.1 m.property.2 ht
    exact typeC_sphericalMultiplicity_irreducible_of_zero_phaseWeight hEntry hV ρ hρ f hf hbs hbl
      c hcs hc0 hc hcl v hv (fun i ↦ by simpa [hm] using hw i)
  · exact typeC_sphericalMultiplicity_irreducible_of_phaseSum_ne_zero hV ρ hρ f hf hbs hbl c hcs hc0
      hc hcl m.val m.property.1 m.property.2 ht v hv hw

set_option backward.isDefEq.respectTransparency false in
/-- For the prescribed type C root family, every irreducible smooth
level-two compact representation with a nonzero spherical fixed space
has irreducible spherical Weyl multiplicity.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_prescribed_sphericalMultiplicity_irreducible
    [IC.Boundaryless] [FiniteDimensional ℝ EC] [T2Space ↥(symplecticOrthogonalSubgroup J)]
    [ConnectedSpace ↥(symplecticOrthogonalSubgroup J)] [CompactSpace ↥(symplecticOrthogonalSubgroup J)]
    [IsTopologicalGroup ↥(symplecticOrthogonalSubgroup J)]
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : R) =
      NormedSpace.exp (t • (d X : R)))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H : 𝔤, H ∈ a ↔ (d H : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K)
    (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) b (φ α) (γ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val = e (b (γ α t)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) (h0 : ∀ α, η α 0 = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := IC) hV ρ)
    (hl : HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IC) (η α) (h0 α)) 2)
    (hfixed : Representation.invariants
      (ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ KC ≤ KC))) ≠ ⊥) :
    Representation.IsIrreducible
      (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A KC)) := by
  apply typeC_prescribed_sphericalMultiplicity_irreducible_of_matrix_exponential
    hEntry b d a hd θ hθ hθi hneg φ hφ η ?_ hs h0 hV ρ hρ hl hfixed
  intro α t
  rw [hη]
  exact typeCPrescribedRootRotation_matrix_exponential b (hφ α).1 e d hde (φ α) (γ α) (hr α) t

end Langlands.RealCoveringGroups
