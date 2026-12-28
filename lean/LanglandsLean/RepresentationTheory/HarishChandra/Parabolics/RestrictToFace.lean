import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights

/-! # The one remaining relative weight line in a wall centralizer -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Parabolic

variable {V I g : Type*} [AddCommGroup V] [Module ℝ V] [LieRing g] [LieAlgebra ℂ g]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {l : Type*} [LieRing l] [LieAlgebra ℂ l]
  {J : V →ₗ[ℝ] l} {j : l →ₗ⁅ℂ⁆ g} {z : V} {r : I}

set_option maxHeartbeats 1200000 in
/-- Taking the zero eigenspace at an open wall leaves one weight line.

Blueprint: harish_chandra.restrict_to_face
-/
theorem HasRelativeWeights.restrict_to_face (h : HasRelativeWeights D γ)
    (hj : Function.Injective j) (hD : ∀ v, j (J v) = D v)
    (hl : ∀ X : g, ⁅D z,X⁆ = 0 ↔ ∃ Y, j Y = X)
    (hc : ∀ i, γ i z = 0 → i = r) :
    HasRelativeWeights J (fun _ : Unit ↦ γ r) := by
  let U := Submodule.span ℂ {Y : l | ∃ f : Dual ℝ V,
    (f = 0 ∨ ∃ _ : Unit, ∃ c : ℝ, c ≠ 0 ∧ f = c • γ r) ∧ ∀ v, ⁅J v,Y⁆ = (f v : ℂ) • Y}
  have ht : ∀ X : g, ⁅D z,X⁆ = 0 → X ∈ U.map j.toLinearMap := by
    apply h.centralizer_le z
    intro X f hf hX hz
    obtain ⟨Y,rfl⟩ := (hl X).mp (by rw [hX,hz,Complex.ofReal_zero,zero_smul])
    refine ⟨Y,Submodule.subset_span ⟨f,?_,fun v ↦ hj ?_⟩,rfl⟩
    · rcases hf with h₀|⟨i,c,hc',rfl⟩
      · exact Or.inl h₀
      rw [LinearMap.smul_apply,smul_eq_mul] at hz
      exact Or.inr ⟨(),c,hc',by rw [hc i ((mul_eq_zero.mp hz).resolve_left hc')]⟩
    rw [j.map_lie,hD,hX,map_smul]
  intro Y _
  obtain ⟨Y',hY,he⟩ := ht (j Y) ((hl _).mpr ⟨Y,rfl⟩)
  exact (hj he) ▸ hY

end Langlands.HarishChandra.Parabolic
