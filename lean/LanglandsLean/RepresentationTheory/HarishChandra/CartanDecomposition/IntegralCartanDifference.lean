import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.DominantIntegralHeight
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealCartanEigenvalue
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.IntegralPositiveChange

/-! # The difference of the absolute height and its Cartan involute -/

noncomputable section

open LieAlgebra LieModule Module
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

variable {s g : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [LieRing g] [LieAlgebra ℂ g] {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Parabolic

set_option maxHeartbeats 2800000 in
/-- The positive space at an absolute dominant split element has an integral grading.

Blueprint: harish_chandra.integral_cartan_difference
-/
theorem integral_cartan_difference [Module.Finite ℂ g]
    (j : s →ₗ⁅ℂ⁆ g) (hin : Function.Injective j)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    (B : (IsKilling.rootSystem t).Base) (H : t)
    (hp : ∀ i ∈ B.support, 0 ≤ (i.val H).re)
    (hr : ∀ α : t.root, ∃ r : ℝ, α.val H = (r : ℂ))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (ht : θ (j H) = -j H)
    (hθ : ∀ U : t, ∃ U' : t, j U' = θ (j U))
    (hc : ∀ U : t, ∀ X : g, ⁅j H,X⁆ = 0 → ⁅j U - θ (j U),X⁆ = 0) :
    ∃ Λ : t, let T := j Λ - θ (j Λ)
      positivePart T = positivePart (j H) ∧
        ∀ X : g, X ≠ 0 → ∀ r : ℝ, 0 < r → ⁅T,X⁆ = (r : ℂ) • X →
          ∃ n : ℕ, 0 < n ∧ (r : ℂ) = (n : ℂ) := by
  obtain ⟨Λ,hΛ⟩ := dominant_integral_height j hin hj B H hp
  refine ⟨Λ,integral_positive_change _ _ ?_⟩
  choose φ hφ using hθ
  obtain ⟨d,f,γ,hf,hl,hw⟩ := ambient_cartan_weights j hj t
  refine le_trans hf.ge (Submodule.span_mono ?_)
  rintro _ ⟨k,rfl⟩
  have hn := hl.ne_zero k
  have h' : θ (f k) ≠ 0 := fun h ↦ hn (θ.injective (h.trans (map_zero θ).symm))
  let β := fun U ↦ γ U k
  let β' := fun U ↦ γ (φ U) k
  have he (U : t) : ⁅j U,f k⁆ = β U • f k := hw U k
  have he' (U : t) : ⁅j U,θ (f k)⁆ = β' U • θ (f k) := by
    have hh := congrArg θ (he (φ U))
    rw [θ.map_lie,hφ,hi,map_smul] at hh
    exact hh
  obtain ⟨r,hr'⟩ := real_cartan_eigenvalue j hj H hr hn (he H)
  have hv : ⁅j H,f k⁆ = (r : ℂ) • f k := (he H).trans (by rw [hr'])
  by_cases hz : r = 0
  · have hz' : ⁅j H,f k⁆ = 0 := by rw [hv,hz,Complex.ofReal_zero,zero_smul]
    exact ⟨r,0,by simp [hz],hv,by rw [hc Λ _ hz',Int.cast_zero,zero_smul]⟩
  have hr'' : β' H = -(r : ℂ) := by
    have hh := congrArg θ hv
    rw [θ.map_lie,ht,neg_lie,map_smul,neg_eq_iff_eq_neg] at hh
    apply smul_left_injective ℂ h'
    change β' H • θ (f k) = -(r : ℂ) • θ (f k)
    rw [← he',hh,neg_smul]
  obtain ⟨m,hm,hp₁,hn₁⟩ := hΛ _ hn β he (by rw [hr',Complex.ofReal_re];exact hz)
  obtain ⟨n,hn',hp₂,hn₂⟩ := hΛ _ h' β' he' (by
    rw [hr'',Complex.neg_re,Complex.ofReal_re];exact neg_ne_zero.mpr hz)
  rw [hr',Complex.ofReal_re] at hp₁ hn₁
  rw [hr'',Complex.neg_re,Complex.ofReal_re] at hp₂ hn₂
  refine ⟨r,m-n,?_,hv,?_⟩
  · rcases lt_or_gt_of_ne hz with hr|hr
    · exact iff_of_false (not_lt.mpr hr.le)
        (not_lt.mpr (sub_nonpos.mpr ((hn₁ hr).le.trans (hp₂ (neg_pos.mpr hr)).le)))
    exact iff_of_true hr (sub_pos.mpr ((hn₂ (neg_neg_of_pos hr)).trans (hp₁ hr)))
  have h₀ := congrArg θ (he' Λ)
  rw [θ.map_lie,hi,map_smul,hi,hn'] at h₀
  rw [sub_lie,he,hm,h₀,Int.cast_sub,sub_smul]

end Langlands.HarishChandra.Jacquet
