import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns

/-! # The two full minimal radicals as spectral subspaces -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet HarishChandra.Parabolic

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  (S : SplitCartan P Δ Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1400000 in
/-- Any interior split direction determines the two minimal radicals.

Blueprint: unitary_shimura.minimal_spectra
-/
theorem SplitCartan.minimal_spectra (N M : Set g)
    (roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (neg : ∀ Y ∈ M, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y)
    (ht : Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤)
    {x : Dual ℝ U} (hx : ∀ i ∈ Δ.support, 0 < x (R.root i)) :
    Submodule.span ℂ N = (⨆ z ∈ {z : ℂ | 0 < z.re}, (ad ℂ g (S.A x)).eigenspace z) ∧
    Submodule.span ℂ M = (⨆ z ∈ {z : ℂ | z.re < 0}, (ad ℂ g (S.A x)).eigenspace z) := by
  suffices h : Submodule.span ℂ N ≤ (⨆ z ∈ {z : ℂ | 0 < z.re}, (ad ℂ g (S.A x)).eigenspace z) ∧
      Submodule.span ℂ M ≤ (⨆ z ∈ {z : ℂ | z.re < 0}, (ad ℂ g (S.A x)).eigenspace z) by
    have he := three_signs (ad ℂ g (S.A x)) _ _ _ ht h.1 h.2 (fun V hv ↦
      End.mem_eigenspace_iff.mpr (by rw [zero_smul]; exact (Submodule.mem_iInf _).mp hv x))
    exact ⟨he.1,he.2.1⟩
  constructor
  · refine Submodule.span_le.mpr fun V hv ↦ ?_
    obtain ⟨i,c,hi,hc,he⟩ := roots V hv
    have hz : ((c * x (R.root i) : ℝ) : ℂ) ∈ {z : ℂ | 0 < z.re} :=
      mul_pos hc (restricted_strict hx hi)
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hz (End.mem_eigenspace_iff.mpr (he x)))
  · refine Submodule.span_le.mpr fun V hv ↦ ?_
    obtain ⟨i,c,hi,hc,he⟩ := neg V hv
    have hz : -((c * x (R.root i) : ℝ) : ℂ) ∈ {z : ℂ | z.re < 0} :=
      neg_neg_of_pos (mul_pos hc (restricted_strict hx hi))
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hz (End.mem_eigenspace_iff.mpr (he x)))

end Langlands.RealCoveringGroups.StandardIntegral
