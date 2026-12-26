import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDExteriorHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDTableFour

/-! # Level of the exterior factor of the mixed compact type -/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false

section
open Matrix RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator Langlands.RealCoveringGroups.SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ} {L R : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

variable
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (hR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "γₗ" => typeACoveredCompactPlaneRotation CL hL
local notation "γᵣ" => typeACoveredCompactPlaneRotation CR hR
local notation "π" => CL.proj.prodMap CR.proj

/-- The identity-based lifts of a paired coordinate-plane rotation. -/
def typeDSpinPairedRotation (e : U) (d c : ℝ) (t : ℝ) : L × R :=
  (γₗ e (d * t), γᵣ e (c * t))

local notation "γ" => typeDSpinPairedRotation CL CR hL hR

@[simp] theorem typeDSpinPairedRotation_zero (e : U) (d c : ℝ) : γ e d c 0 = 1 := by
  simp [typeDSpinPairedRotation]

theorem typeDSpinPairedRotation_add (e : U) (d c x y : ℝ) :
    γ e d c (x+y) = γ e d c x * γ e d c y := by
  simp only [typeDSpinPairedRotation, mul_add, Prod.mk_mul_mk, typeACoveredCompactPlaneRotation_add]

/-- The tangent vectors of all unit-speed paired plane rotations. -/
def typeDSpinPairedRootVectors
    (x : U × ({s : ℝ // s = 1 ∨ s = -1} × {s : ℝ // s = 1 ∨ s = -1})) :
    letI := typeACoveredCompactChartedSpace CL hL
    letI := typeACoveredCompactChartedSpace CR hR
    GroupLieAlgebra ((Iₒ).prod Iₒ) (L × R) := by
  letI := typeACoveredCompactChartedSpace CL hL
  letI := typeACoveredCompactChartedSpace CR hR
  exact rootCompactGenerator (I := (Iₒ).prod Iₒ) (γ x.1 x.2.1.val x.2.2.val)
    (typeDSpinPairedRotation_zero CL CR hL hR x.1 x.2.1.val x.2.2.val)

theorem contMDiff_typeDSpinPairedRotation (e : U) (d c : ℝ) :
    letI := typeACoveredCompactChartedSpace CL hL
    letI := typeACoveredCompactChartedSpace CR hR
    ContMDiff 𝓘(ℝ, ℝ) ((Iₒ).prod Iₒ) ∞ (γ e d c) := by
  letI := typeACoveredCompactChartedSpace CL hL
  letI := typeACoveredCompactChartedSpace CR hR
  exact ((contMDiff_typeACoveredCompactPlaneRotation CL hL e).comp (contMDiff_const.mul contMDiff_id)).prodMk
    ((contMDiff_typeACoveredCompactPlaneRotation CR hR e).comp (contMDiff_const.mul contMDiff_id))

/-- A continuous identity-based curve on the covered compact product
is determined by its two matrix projections. -/
theorem eq_typeDSpinPairedRotation_of_projection
    (v : ℝ → L × R) (hv : Continuous v) (hv₀ : v 0 = 1)
    (e : U) (d c : ℝ)
    (he : ∀ t, π (v t) = (typeACompactPlaneRotation e (d * t), typeACompactPlaneRotation e (c * t))) :
    v = γ e d c := by
  have h₁ : (fun t ↦ (v t).1) = fun t ↦ γₗ e (d * t) := by
    apply hL.eq_of_comp_eq hv.fst ((γₗ e).continuous.comp (continuous_const.mul continuous_id))
      (a := (0 : ℝ))
    · funext t
      exact (congrArg Prod.fst (he t)).trans (typeACoveredCompactPlaneRotation_proj CL hL e _).symm
    · simp [hv₀]
  have h₂ : (fun t ↦ (v t).2) = fun t ↦ γᵣ e (c * t) := by
    apply hR.eq_of_comp_eq hv.snd ((γᵣ e).continuous.comp (continuous_const.mul continuous_id))
      (a := (0 : ℝ))
    · funext t
      exact (congrArg Prod.snd (he t)).trans (typeACoveredCompactPlaneRotation_proj CR hR e _).symm
    · simp [hv₀]
  exact funext fun t ↦ Prod.ext (congrFun h₁ t) (congrFun h₂ t)

variable [PathConnectedSpace L] [PathConnectedSpace R]

/-- A full lifted coordinate turn is the covering involution for either orientation. -/
private theorem typeACoveredCompactPlaneRotation_signed_fullTurn
    {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [PathConnectedSpace T]
    (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) T)
    (hC : IsCoveringMap (C.proj : T → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (e : U) (l : ℝ) (hl : l = 1 ∨ l = -1) :
    typeACoveredCompactPlaneRotation C hC e (l * (2 * Real.pi)) = C.z := by
  letI : T2Space T := ⟨fun x y hxy ↦ by
    by_cases he : C.proj x = C.proj y
    · exact hC.isSeparatedMap x y he hxy
    · obtain ⟨V₁, V₂, hV₁, hV₂, hx, hy, hVV⟩ := t2_separation he
      refine ⟨C.proj ⁻¹' V₁, C.proj ⁻¹' V₂,
        hV₁.preimage hC.continuous, hV₂.preimage hC.continuous, hx, hy, ?_⟩
      exact Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ Set.disjoint_left.mp hVV hz₁ hz₂⟩
  let u := typeACoveredCompactPlaneRotation C hC e
  have hU : u (2 * Real.pi) = C.z := typeACoveredCompactPlaneRotation_two_pi_eq_z C hC e
  rcases hl with rfl | rfl
  · simpa only [one_mul] using hU
  · have h := typeACoveredCompactPlaneRotation_add C hC e (2 * Real.pi) (-(2 * Real.pi))
    rw [add_neg_cancel, typeACoveredCompactPlaneRotation_zero, hU] at h
    have he := congrArg (fun z : T ↦ C.z * z) h.symm
    have hneg : u (-(2 * Real.pi)) = C.z := by
      simpa only [mul_one, ← mul_assoc, C.z_mul_z, one_mul] using he
    simpa only [neg_one_mul] using hneg

/-- A full paired turn is the diagonal covering involution, for either
orientation on each plane. -/
theorem typeDSpinPairedRotation_two_pi (e : U) (d c : ℝ)
    (hd : d = 1 ∨ d = -1) (hc : c = 1 ∨ c = -1) :
    γ e d c (2 * Real.pi) = (CL.z, CR.z) := by
  exact Prod.ext
    (typeACoveredCompactPlaneRotation_signed_fullTurn CL hL e d hd)
    (typeACoveredCompactPlaneRotation_signed_fullTurn CR hR e c hc)

theorem typeDSpinPairedRotation_four_pi (e : U) (d c : ℝ)
    (hd : d = 1 ∨ d = -1) (hc : c = 1 ∨ c = -1) : γ e d c (4 * Real.pi) = 1 := by
  rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
    typeDSpinPairedRotation_add CL CR hL hR, typeDSpinPairedRotation_two_pi CL CR hL hR e d c hd hc]
  exact Prod.ext CL.z_mul_z CR.z_mul_z
end
open Matrix Module RealCoveringGroup Representation Set
open scoped ContDiff Manifold Matrix.Norms.Operator Langlands.RealCoveringGroups.SpecialOrthogonalCayley TensorProduct
attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "V[" k "]" => ↥(⋀[ℂ]^k (J → ℂ))
local notation "P[" k "]" => compactExteriorPowerRepresentation (ι := J) k
attribute [local instance] complexModuleReal complexModuleScalarTower

private local instance (k : ℕ) : AddCommGroup (V[k] ⊗[ℂ] V[0]) :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
/-- The exterior representation is smooth and has level at most one
along every normalized matrix plane rotation. -/
theorem exists_smooth_levelOne_compactExteriorPower (k : ℕ) :
    ∃ hs : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance P[k],
    HasRepresentationLevelAtMost (I := Iₒ) inferInstance P[k] hs
      (fun e : U ↦ rootCompactGenerator (I := Iₒ) (typeACompactPlaneRotation e)
        (typeACompactPlaneRotation_zero e)) 1 := by
  let ρ : Representation ℂ SO (V[k] ⊗[ℂ] V[0]) :=
    matrixExteriorTensorOfDegrees (typeDExteriorCoordinateAction n)
      (typeDExteriorCoordinateAction n) k 0
  let hρ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance ρ :=
    typeDExterior_smooth_with_degree_zero (n := n) k
  let E : Representation.Equiv P[k] ρ := (compactExteriorTrivialFactorEquiv (n := n) k).symm
  let hs : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance P[k] :=
    isSmoothFiniteRepresentation_of_injective_intertwining
      (V := V[k] ⊗[ℂ] V[0]) (W := V[k]) inferInstance inferInstance
      ρ P[k] hρ E.toLinearEquiv.toLinearMap E.injective
      (fun g x ↦ E.toIntertwiningMap.isIntertwining _ _ g x)
  refine ⟨hs, by norm_num, fun e ↦ ?_⟩
  let m (i : J) : ℤ := (if i = e (.inl 0) then 1 else 0) - (if i = e (.inl 1) then 1 else 0)
  obtain ⟨b, hb⟩ := typeACompactPlaneRotation_coordinate_weights e
  let w (A : powersetCard J k) : ℤ := ∑ i, m (powersetCard.ofFinEmbEquiv.symm A i)
  apply rotationSpectralNormBound_of_exponential_basis inferInstance P[k] hs _
    (contMDiff_typeACompactPlaneRotation_cayley e) (typeACompactPlaneRotation_zero e)
    (b.exteriorPower k) w _ 1
  · intro A
    have hweights : (-1 : ℤ) ≤ w A ∧ w A ≤ 1 := by
      simpa only [w, m, powersetCard.ofFinEmbEquiv_symm_apply] using
        subset_planeWeight_bounds (e (.inl 0)) (e (.inl 1)) A
    rw [Complex.norm_intCast, abs_le]
    exact ⟨by exact_mod_cast hweights.1, by exact_mod_cast hweights.2⟩
  · intro t A
    exact exteriorPower_eigenbasis_of_diagonal_curve k b _ m t (hb t) A

section Product

variable {L R F : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [PathConnectedSpace L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [PathConnectedSpace R]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (hR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
local notation "Γ" => typeDSpinPairedRotation CL CR hL hR
local notation "Γ₀" => typeDSpinPairedRotation_zero CL CR hL hR
local notation "Q" => typeDSpinPairedRootVectors CL CR hL hR
local notation "Γᵣ" => typeACoveredCompactPlaneRotation CR hR
local notation "Zᵣ" => fun e : U ↦ rootCompactGenerator (I := Iₒ) (Γᵣ e)
  (typeACoveredCompactPlaneRotation_zero CR hR e)

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a representation back from the right compact factor retains
the level bound for the normalized paired rotations. -/
theorem hasRepresentationLevelAtMost_typeDSpin_snd (τ : Representation ℂ R F) :
    letI := typeACoveredCompactChartedSpace CL hL
    letI := typeACoveredCompactChartedSpace CR hR
    ∀ (hτ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance τ)
      (c : ℝ) (hτl : HasRepresentationLevelAtMost (I := Iₒ) inferInstance τ hτ Zᵣ c),
      HasRepresentationLevelAtMost (I := (Iₒ).prod Iₒ) inferInstance
        (τ.comp (MonoidHom.snd L R))
        (hτ.comp _ contMDiff_snd) Q c := by
  letI := typeACoveredCompactChartedSpace CL hL
  letI := typeACoveredCompactChartedSpace CR hR
  intro hτ c hτl
  apply hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    (I := Iₒ) (I' := (Iₒ).prod Iₒ)
    (ι' := U × ({s : ℝ // s = 1 ∨ s = -1} × {s : ℝ // s = 1 ∨ s = -1}))
    inferInstance τ hτ
    (MonoidHom.snd L R) contMDiff_snd Prod.fst (fun e t ↦ Γᵣ e t)
    (fun x ↦ Γ x.1 x.2.1.val x.2.2.val)
    (contMDiff_typeACoveredCompactPlaneRotation CR hR)
    (fun x ↦ contMDiff_typeDSpinPairedRotation CL CR hL hR x.1 x.2.1.val x.2.2.val)
    (typeACoveredCompactPlaneRotation_zero CR hR) (fun _ ↦ Γ₀ _ _ _) _ c hτl
  rintro ⟨e, ⟨d, hd⟩, ⟨c, hc⟩⟩
  rcases hc with rfl | rfl
  · exact Or.inl (fun t ↦ by simp [typeDSpinPairedRotation])
  · exact Or.inr (fun t ↦ by simp [typeDSpinPairedRotation])

section TensorBounds

private local instance (k : ℕ) (hk : 2 * k = Fintype.card J) (a : ℂ) :
    AddCommGroup ↥((compactMiddleExteriorEigenspace («J» := J) k hk a).toSubmodule) :=
  Submodule.addCommGroup _

private local instance (X Y : Type*) [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] : AddCommGroup (X ⊗[ℂ] Y) :=
  TensorProduct.addCommGroup

attribute [local irreducible] IsSmoothFiniteRepresentation HasRepresentationLevelAtMost

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
/-- The exterior factor and a spin factor of level one-half have level at
most three-halves on every normalized paired rotation. -/
theorem exists_smooth_level_typeDSpinExterior (k : ℕ) (τ : Representation ℂ R F) :
    letI := typeACoveredCompactChartedSpace CL hL
    letI := typeACoveredCompactChartedSpace CR hR
    ∀ (hτ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance τ)
      (hτl : HasRepresentationLevelAtMost (I := Iₒ) inferInstance τ hτ Zᵣ (1 / 2)),
    let ρ : Representation ℂ (L × R) (V[k] ⊗[ℂ] F) :=
      Representation.tprod (P[k].comp (CL.proj.comp (MonoidHom.fst L R)))
        (τ.comp (MonoidHom.snd L R))
    ∃ hs : IsSmoothFiniteRepresentation (K := L × R) (W := V[k] ⊗[ℂ] F)
      (I := (Iₒ).prod Iₒ)
      (inferInstance : Module.Finite ℂ (V[k] ⊗[ℂ] F)) ρ,
      HasRepresentationLevelAtMost (K := L × R) (V := V[k] ⊗[ℂ] F)
        (I := (Iₒ).prod Iₒ)
        (inferInstance : Module.Finite ℂ (V[k] ⊗[ℂ] F)) ρ hs Q
        (by exact (3 / 2 : ℝ)) := by
  letI := typeACoveredCompactChartedSpace CL hL
  letI := typeACoveredCompactChartedSpace CR hR
  intro hτ hτl
  intro ρ
  let hP := (exists_smooth_levelOne_compactExteriorPower (n := n) k).choose
  have hl := (exists_smooth_levelOne_compactExteriorPower (n := n) k).choose_spec
  let p : L × R →* SO := CL.proj.comp (MonoidHom.fst L R)
  let q := MonoidHom.snd L R
  have hp : ContMDiff ((Iₒ).prod Iₒ) Iₒ ∞ p :=
    (localHomeomorphPullback_isLocalDiffeomorph (V := ↥S) hL.isLocalHomeomorph).contMDiff.comp contMDiff_fst
  have hq : ContMDiff ((Iₒ).prod Iₒ) Iₒ ∞ q := contMDiff_snd
  let σ : Representation ℂ (L × R) V[k] := P[k].comp p
  let υ : Representation ℂ (L × R) F := τ.comp q
  let hsσ : IsSmoothFiniteRepresentation (K := L × R) (W := V[k])
      (I := (Iₒ).prod Iₒ) inferInstance σ := hP.comp p hp
  let hsυ : IsSmoothFiniteRepresentation (K := L × R) (W := F)
      (I := (Iₒ).prod Iₒ) inferInstance υ := hτ.comp q hq
  let hT : IsSmoothFiniteRepresentation (K := L × R) (W := V[k] ⊗[ℂ] F)
      (I := (Iₒ).prod Iₒ) inferInstance ρ :=
    (isSmoothFiniteRepresentation_tprod (K := L × R) (V := V[k]) (W := F)
      (I := (Iₒ).prod Iₒ) σ υ inferInstance inferInstance hsσ hsυ).choose_spec
  refine Exists.intro (p := fun hs : IsSmoothFiniteRepresentation
      (K := L × R) (W := V[k] ⊗[ℂ] F) (I := (Iₒ).prod Iₒ) inferInstance ρ ↦
    HasRepresentationLevelAtMost (K := L × R) (V := V[k] ⊗[ℂ] F)
      (I := (Iₒ).prod Iₒ) inferInstance ρ hs Q (3 / 2 : ℝ)) hT ?_
  unfold HasRepresentationLevelAtMost
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rcases x with ⟨e, ⟨d, hd⟩, ⟨c, hc⟩⟩
  let γ := Γ e d c
  have hs := contMDiff_typeDSpinPairedRotation CL CR hL hR e d c
  have hz := Γ₀ e d c
  have hleft : ∀ z, (imaginaryFiniteRepresentationDifferential
      (inferInstance : Module.Finite ℂ V[k]) σ hsσ
      (rootCompactGenerator (I := (Iₒ).prod Iₒ) γ hz)).HasEigenvalue z → ‖z‖ ≤ 1 := by
    have h := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
      (I := Iₒ) (I' := (Iₒ).prod Iₒ) inferInstance P[k]
      hP p hp (fun _ : Unit ↦ e) typeACompactPlaneRotation (fun _ ↦ γ)
      contMDiff_typeACompactPlaneRotation_cayley (fun _ ↦ hs)
      typeACompactPlaneRotation_zero (fun _ ↦ hz) (fun _ ↦ by
        rcases hd with rfl | rfl
        · exact Or.inl (fun t ↦ by simp [p, γ, typeDSpinPairedRotation])
        · exact Or.inr (fun t ↦ by simp [p, γ, typeDSpinPairedRotation])) 1 hl
    unfold HasRepresentationLevelAtMost at h
    exact h.2 ()
  have hright : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance υ hsυ
      (rootCompactGenerator (I := (Iₒ).prod Iₒ) γ hz)).HasEigenvalue z → ‖z‖ ≤ 1 / 2 := by
    have h := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
      (I := Iₒ) (I' := (Iₒ).prod Iₒ) inferInstance τ
      hτ q hq (fun _ : Unit ↦ e) (fun e t ↦ Γᵣ e t) (fun _ ↦ γ)
      (contMDiff_typeACoveredCompactPlaneRotation CR hR) (fun _ ↦ hs)
      (typeACoveredCompactPlaneRotation_zero CR hR) (fun _ ↦ hz) (fun _ ↦ by
        rcases hc with rfl | rfl
        · exact Or.inl (fun t ↦ by simp [q, γ, typeDSpinPairedRotation])
        · exact Or.inr (fun t ↦ by simp [q, γ, typeDSpinPairedRotation])) (1 / 2) hτl
    unfold HasRepresentationLevelAtMost at h
    exact h.2 ()
  simpa only [typeDSpinPairedRootVectors, σ, υ, ρ, p, q,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
    rotationSpectralNormBound_tprod_of_period (I := (Iₒ).prod Iₒ) σ υ hsσ hsυ hT γ hs hz
      (typeDSpinPairedRotation_add CL CR hL hR e d c)
      (4 * Real.pi) (by positivity) (typeDSpinPairedRotation_four_pi CL CR hL hR e d c hd hc)
      1 (1 / 2) hleft hright

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
/-- The mixed Hodge constituent inherits the level bound of the full
exterior-spin representation. -/
theorem exists_smooth_level_typeDSpinMiddleExterior (k : ℕ) (hk : 2*k = Fintype.card J)
    (a : ℂ) (τ : Representation ℂ R F) :
    letI := typeACoveredCompactChartedSpace CL hL
    letI := typeACoveredCompactChartedSpace CR hR
    ∀ (hτ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance τ)
      (hτl : HasRepresentationLevelAtMost (I := Iₒ) inferInstance τ hτ Zᵣ (1 / 2)),
    let E := compactMiddleExteriorEigenspace («J» := J) k hk a
    let p := CL.proj.comp (MonoidHom.fst L R)
    let v : Representation ℂ (L × R) F := τ.comp (MonoidHom.snd L R)
    let ρ : Representation ℂ (L × R) (↥(E.toSubmodule) ⊗[ℂ] F) :=
      Representation.tprod (E.toRepresentation.comp p) v
    ∃ hs : IsSmoothFiniteRepresentation (K := L × R) (W := ↥(E.toSubmodule) ⊗[ℂ] F)
      (I := (Iₒ).prod Iₒ)
      (inferInstance : Module.Finite ℂ (↥(E.toSubmodule) ⊗[ℂ] F)) ρ,
      HasRepresentationLevelAtMost (K := L × R) (V := ↥(E.toSubmodule) ⊗[ℂ] F)
        (I := (Iₒ).prod Iₒ)
        (inferInstance : Module.Finite ℂ (↥(E.toSubmodule) ⊗[ℂ] F)) ρ hs Q
        (by exact (3 / 2 : ℝ)) := by
  letI := typeACoveredCompactChartedSpace CL hL
  letI := typeACoveredCompactChartedSpace CR hR
  intro hτ hτl
  intro E p v ρ
  let hs := (exists_smooth_level_typeDSpinExterior CL CR hL hR k τ hτ hτl).choose
  have hl := (exists_smooth_level_typeDSpinExterior CL CR hL hR k τ hτ hτl).choose_spec
  let σ : Representation ℂ (L × R) (V[k] ⊗[ℂ] F) := Representation.tprod (P[k].comp p) v
  let j : IntertwiningMap ρ σ :=
    { toLinearMap := TensorProduct.map E.toSubmodule.subtype LinearMap.id
      isIntertwining' := fun g ↦ by
        apply TensorProduct.ext'
        intro x y
        rfl }
  have hj : Function.Injective j :=
    TensorProduct.map_injective_of_flat_flat E.toSubmodule.subtype LinearMap.id
      Subtype.val_injective Function.injective_id
  let hρ := isSmoothFiniteRepresentation_of_injective_intertwining
    (I := (Iₒ).prod Iₒ) (V := V[k] ⊗[ℂ] F) (W := ↥(E.toSubmodule) ⊗[ℂ] F)
    inferInstance inferInstance σ ρ hs j.toLinearMap hj (j.isIntertwining _ _)
  exact ⟨hρ, hl.of_injective_intertwining j hj⟩

end TensorBounds

end Product

end Langlands.RealCoveringGroups
