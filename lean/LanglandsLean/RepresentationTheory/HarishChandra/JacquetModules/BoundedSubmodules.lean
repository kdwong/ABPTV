import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundedExponents
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform

/-! # Submodules and ordinary eigenforms -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V} {i : u →ₗ⁅ℂ⁆ g} {H : g} {b c : ℝ}
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ End ℂ W}

/-- Extend a linear form from the image of an injection by a linear
left inverse. The intertwining relation is used only on the image.

Blueprint: harish_chandra.bounded_submodules
-/
theorem HasBoundedExponents.submodule (h : HasBoundedExponents ρ σ i H b c)
    (q : Hom τ δ ρ σ) (hq : Function.Injective q) : HasBoundedExponents τ δ i H b c := by
  obtain ⟨s,hs⟩ := q.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hq)
  have he (w) : s (q w) = w := LinearMap.congr_fun hs w
  rintro U f η ⟨w,hw,hw'⟩ hf hη
  let L : Subrepresentation (joint ρ σ) :=
    ⟨U.toSubmodule.map q.toLinearMap,fun m ↦ by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,U.apply_mem_toSubmodule m hx,q.isIntertwining _ _ m x⟩⟩
  refine h L (f.comp s) η ⟨q w,⟨w,hw,rfl⟩,by rw [LinearMap.comp_apply,he]; exact hw'⟩ ?_ ?_
  · rintro Y _ ⟨x,hx,rfl⟩
    change f (s (σ (i Y) (q x))) = 0
    rw [← Hom.lie,he]
    exact hf Y _ hx
  rintro _ ⟨x,hx,rfl⟩
  change f (s (σ H (q x))) = η • f (s (q x))
  rw [← Hom.lie,he,he]
  exact hη x hx

/-- A nonzero finite quotient stable under an endomorphism has an eigenform.

Blueprint: harish_chandra.bounded_submodules
-/
theorem exists_ordinary_eigenform {U : Submodule ℂ V} [Module.Finite ℂ (V ⧸ U)]
    {A : End ℂ V} (hn : U ≠ ⊤) (h : ∀ v ∈ U, A v ∈ U) :
    ∃ (f : Dual ℂ V) (η : ℂ), f ≠ 0 ∧ (∀ v ∈ U, f v = 0) ∧ ∀ v, f (A v) = η • f v := by
  have : Module.Finite ℂ U.dualAnnihilator := Submodule.finite_dualAnnihilator_iff.mpr inferInstance
  have hv : ∃ f ∈ U.dualAnnihilator, f ≠ 0 := by
    by_contra! he
    exact hn (Submodule.dualAnnihilator_eq_bot_iff.mp (bot_unique fun f hf ↦ he f hf))
  obtain ⟨f,hf,hf₀,he⟩ := common_vector (fun _ : Unit ↦ A.dualMap)
    (fun _ _ _ ↦ rfl) U.dualAnnihilator hv
    (fun _ g hg ↦ (U.mem_dualAnnihilator _).mpr fun v hv ↦
      (U.mem_dualAnnihilator _).mp hg _ (h v hv))
  obtain ⟨η,hη⟩ := he ()
  exact ⟨f,η,hf₀,(U.mem_dualAnnihilator f).mp hf,fun v ↦ LinearMap.congr_fun hη v⟩

end Langlands.HarishChandra.Jacquet
