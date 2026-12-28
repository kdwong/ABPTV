import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CountRootRays
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.HomogeneousCoordinates

/-! # Restricted weight spaces of the opposite radical -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral.SplitCartan

open HarishChandra.Parabolic

variable {ι X Y J K g : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} {b : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (S : SplitCartan P b Z)

/-- The simultaneous adjoint space of weight minus the given vector.

Blueprint: unitary_shimura.radial_multiplicity
-/
def oppositeWeightSpace (v : X) : Submodule ℂ g :=
  ⨅ y, (ad ℂ g (S.A y)).eigenspace (-(y v : ℂ))

/-- In a nonreduced system a multiple root contributes with its radial factor.

Blueprint: unitary_shimura.radial_multiplicity
-/
def radialMultiplicity (D : Finset ℝ) (k : ι) : ℝ :=
  ∑ d ∈ D, d * (finrank ℂ (S.oppositeWeightSpace (d • R.root k)) : ℝ)

variable [Fintype ι] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 1400000 in
/-- The trace contribution of all roots over a positive reduced root.

Blueprint: unitary_shimura.radial_dimension
-/
theorem radial_count {δ : Dual ℝ X} (hδ : ∀ j ∈ b.support, 0 < δ (R.root j))
    {I : Type*} [Fintype I] [DecidableEq I] (f : I → g) (r : g →ₗ[ℂ] I → ℂ)
    (hr : ∀ i j, r (f i) j = if i = j then 1 else 0)
    (hf : Submodule.span ℂ (Set.range f) =
      ⨆ z ∈ {z : ℂ | z.re < 0}, (ad ℂ g (S.A δ)).eigenspace z)
    (α : I → ι) (c : I → ℝ) (hα : ∀ i, b.IsPos (α i)) (hc : ∀ i, 0 < c i)
    (hw : ∀ x j, ⁅S.A x,f j⁆ = -((c j * x (R.root (α j)) : ℝ) : ℂ) • f j)
    (D : Finset ℝ) (hd : ∀ i, c i ∈ D) (hp : ∀ d ∈ D, 0 < d) (k : ι) :
    (∑ i, if α i = k then c i else 0) = if b.IsPos k then S.radialMultiplicity D k else 0 := by
  by_cases hk : b.IsPos k
  · rw [if_pos hk,count_root_rays hδ α c hα hc D hd hk]
    unfold radialMultiplicity
    refine Finset.sum_congr rfl fun d h ↦ ?_
    have he : S.oppositeWeightSpace (d • R.root k) ≤ Submodule.span ℂ (Set.range f) := by
      rw [hf]
      refine (iInf_le _ δ).trans (le_iSup₂_of_le (-(δ (d • R.root k) : ℂ)) ?_ le_rfl)
      change (-(δ (d • R.root k) : ℂ)).re < 0
      rw [Complex.neg_re,Complex.ofReal_re,map_smul,smul_eq_mul,neg_lt_zero]
      exact mul_pos (hp d h) (restricted_strict hδ hk)
    have hh := homogeneous_coordinates (fun y ↦ ad ℂ g (S.A y)) f r hr
      (fun j ↦ c j • R.root (α j)) (fun y j ↦ by rw [map_smul,smul_eq_mul]; exact hw y j)
      (d • R.root k) he
    rw [← hh]
    rfl
  have hn (i) : α i ≠ k := fun e ↦ hk (e ▸ hα i)
  simp [hn,hk]

end Langlands.RealCoveringGroups.StandardIntegral.SplitCartan
