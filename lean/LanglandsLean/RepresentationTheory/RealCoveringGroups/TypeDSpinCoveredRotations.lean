import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteRotationKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel

/-! # Normalized plane rotations in the two covering compact factors -/

noncomputable section

open Matrix RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator Langlands.RealCoveringGroups.SpecialOrthogonalCayley

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option Elab.async false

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

end Langlands.RealCoveringGroups
