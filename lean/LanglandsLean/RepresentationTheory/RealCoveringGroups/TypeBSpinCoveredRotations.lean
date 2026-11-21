import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteRotationKernel

/-! Identity-based root rotations in the definite compact factors of type B. -/

noncomputable section

open Matrix RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

variable {m n : ℕ} {L R : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]

local notation "SO[" p "]" => Matrix.specialOrthogonalGroup (Fin (p + 1)) ℝ
local notation "U[" p "]" => (Fin 2 ⊕ Fin (Fintype.card (Fin (p + 1)) - 2)) ≃ Fin (p + 1)
local notation "S[" p "]" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (Fin (p + 1)) ℝ)
local notation "I[" p "]" => 𝓘(ℝ, ↥S[p])

variable (CL : AlgebraicDoubleCover SO[m] L) (CR : AlgebraicDoubleCover SO[n] R)
  (hL : IsCoveringMap (CL.proj : L → SO[m])) (hR : IsCoveringMap (CR.proj : R → SO[n]))

local notation "γₗ" => typeACoveredCompactPlaneRotation CL hL
local notation "γᵣ" => typeACoveredCompactPlaneRotation CR hR
local notation "π" => CL.proj.prodMap CR.proj

/-- The based lifts of the two orthogonal rotations. The left and
right planes may be in spaces of different dimensions. -/
def typeBSpinPairedRotation (e : U[m]) (f : U[n]) (b c : ℝ) (t : ℝ) : L × R :=
  (γₗ e (b * t), γᵣ f (c * t))

local notation "γ" => typeBSpinPairedRotation CL CR hL hR

@[simp] theorem typeBSpinPairedRotation_zero (e : U[m]) (f : U[n]) (b c : ℝ) :
    γ e f b c 0 = 1 := by simp [typeBSpinPairedRotation]

theorem typeBSpinPairedRotation_add (e : U[m]) (f : U[n]) (b c x y : ℝ) :
    γ e f b c (x + y) = γ e f b c x * γ e f b c y := by
  simp only [typeBSpinPairedRotation, mul_add, Prod.mk_mul_mk,
    typeACoveredCompactPlaneRotation_add]

theorem contMDiff_typeBSpinPairedRotation (e : U[m]) (f : U[n]) (b c : ℝ) :
    letI : ChartedSpace ↥S[m] L := typeACoveredCompactChartedSpace CL hL
    letI : ChartedSpace ↥S[n] R := typeACoveredCompactChartedSpace CR hR
    ContMDiff 𝓘(ℝ, ℝ) ((I[m]).prod I[n]) ∞ (γ e f b c) := by
  letI : ChartedSpace ↥S[m] L := typeACoveredCompactChartedSpace CL hL
  letI : ChartedSpace ↥S[n] R := typeACoveredCompactChartedSpace CR hR
  exact ((contMDiff_typeACoveredCompactPlaneRotation CL hL e).comp
    (contMDiff_const.mul contMDiff_id)).prodMk
    ((contMDiff_typeACoveredCompactPlaneRotation CR hR f).comp (contMDiff_const.mul contMDiff_id))

/-- A continuous rotation based at the identity is determined by its
two projected orthogonal rotations. -/
theorem eq_typeBSpinPairedRotation_of_projection
    (v : ℝ → L × R) (hv : Continuous v) (hv₀ : v 0 = 1)
    (e : U[m]) (f : U[n]) (b c : ℝ)
    (he : ∀ t, π (v t) = (typeACompactPlaneRotation e (b * t), typeACompactPlaneRotation f (c * t))) :
    v = γ e f b c := by
  have h₁ : (fun t ↦ (v t).1) = fun t ↦ γₗ e (b * t) := by
    apply hL.eq_of_comp_eq hv.fst ((γₗ e).continuous.comp (continuous_const.mul continuous_id))
      (a := (0 : ℝ))
    · funext t
      exact (congrArg Prod.fst (he t)).trans (typeACoveredCompactPlaneRotation_proj CL hL e _).symm
    · simp [hv₀]
  have h₂ : (fun t ↦ (v t).2) = fun t ↦ γᵣ f (c * t) := by
    apply hR.eq_of_comp_eq hv.snd ((γᵣ f).continuous.comp (continuous_const.mul continuous_id))
      (a := (0 : ℝ))
    · funext t
      exact (congrArg Prod.snd (he t)).trans (typeACoveredCompactPlaneRotation_proj CR hR f _).symm
    · simp [hv₀]
  exact funext fun t ↦ Prod.ext (congrFun h₁ t) (congrFun h₂ t)

private theorem coveredPlaneRotation_orientedFullTurn {p : ℕ} {H : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ConnectedSpace H] [T2Space H]
    (C : AlgebraicDoubleCover SO[p] H) (hp : IsCoveringMap (C.proj : H → SO[p]))
    (e : U[p]) (b : ℝ) (hb : b = 1 ∨ b = -1) :
    typeACoveredCompactPlaneRotation C hp e (b * (2 * Real.pi)) = C.z := by
  let u := typeACoveredCompactPlaneRotation C hp e
  have hU : u (2 * Real.pi) = C.z := typeACoveredCompactPlaneRotation_two_pi_eq_z C hp e
  rcases hb with rfl | rfl
  · simpa only [one_mul] using hU
  · have h := typeACoveredCompactPlaneRotation_add C hp e (2 * Real.pi) (-(2 * Real.pi))
    rw [add_neg_cancel, typeACoveredCompactPlaneRotation_zero, hU] at h
    have he := congrArg (fun z : H ↦ C.z * z) h.symm
    simpa only [mul_one, ← mul_assoc, C.z_mul_z, one_mul, neg_one_mul, neg_mul] using he

/-- Either orientation of a long-root half turn has square equal to
the diagonal scalar. -/
theorem typeBSpinPairedRotation_long_halfTurn_sq [ConnectedSpace L] [ConnectedSpace R]
    [T2Space L] [T2Space R]
    (e : U[m]) (f : U[n]) (b c : ℝ) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    γ e f b c Real.pi * γ e f b c Real.pi = (CL.z, CR.z) := by
  rw [← typeBSpinPairedRotation_add, ← two_mul]
  exact Prod.ext (coveredPlaneRotation_orientedFullTurn CL hL e b hb)
    (coveredPlaneRotation_orientedFullTurn CR hR f c hc)

/-- A short-root half turn is the left scalar, for either orientation. -/
theorem typeBSpinPairedRotation_short_halfTurn [ConnectedSpace L] [T2Space L]
    (e : U[m]) (f : U[n]) (b : ℝ) (hb : b = 2 ∨ b = -2) :
    γ e f b 0 Real.pi = (CL.z, 1) := by
  apply Prod.ext
  · rcases hb with rfl | rfl
    · simpa only [typeBSpinPairedRotation, one_mul] using
        coveredPlaneRotation_orientedFullTurn CL hL e 1 (Or.inl rfl)
    · simpa only [typeBSpinPairedRotation, neg_mul, neg_one_mul, one_mul] using
        coveredPlaneRotation_orientedFullTurn CL hL e (-1) (Or.inr rfl)
  · simp [typeBSpinPairedRotation]

end Langlands.RealCoveringGroups
