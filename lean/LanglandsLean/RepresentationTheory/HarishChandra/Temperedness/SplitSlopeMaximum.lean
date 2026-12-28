import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitVariables

/-! # A finite maximum for a collection of split slopes -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} {b : R.Base}

local notation "D" => (Dual ℝ X × Dual ℝ X)

variable [R.IsRootSystem] (b : R.Base)

set_option maxHeartbeats 950000 in
/-- Only closure under the simple reflections is required.

Blueprint: unitary_shimura.split_slope_maximum
-/
theorem split_slope_maximum (Q : (D → ℂ) → Prop)
    (hs : ∀ i : b.support, ∀ f, Q f →
      Q (fun y ↦ f (splitPull R (RootPairing.weylGroup.ofIdx R i) y)))
    (ha : ∀ f, Q f → ∀ y y', f (y - y',0) = f (y,0) - f (y',0))
    (f : D → ℂ) (hf : Q f) :
    ∃ w : R.weylGroup, Q (fun y ↦ f (splitPull R w y)) ∧
      ∀ i : b.support, 0 ≤ (f (splitPull R w (R.coroot' i,0))).re := by
  let H : Dual ℝ X := b.toWeightBasis.constr ℝ fun _ ↦ 1
  have hH (j : b.support) : H (R.root j) = 1 := by
    rw [← b.toWeightBasis_apply j]
    exact Module.Basis.constr_basis _ _ _ _
  let W := {w : R.weylGroup | Q (fun y ↦ f (splitPull R w y))}
  have : Finite R.weylGroup := RootPairing.finite_weylGroup R
  have : Nonempty W := ⟨⟨1,by change Q (fun y ↦ f (splitPull R 1 y));simpa only [splitPull_one] using hf⟩⟩
  obtain ⟨⟨w,hw⟩,hmax⟩ := Finite.exists_max
    (fun w : W ↦ (f (splitPull R w.val (H,0))).re)
  let F := fun y ↦ f (splitPull R w y)
  refine ⟨w,hw,fun i ↦ ?_⟩
  let s := RootPairing.weylGroup.ofIdx R i
  have he : splitPull R s (H,0) = (H - R.coroot' i,0) := by
    apply Prod.ext
    · apply LinearMap.ext
      intro z
      change H (s • z) = H z - R.coroot' i z
      rw [RootPairing.weylGroup.ofIdx_smul,RootPairing.Equiv.reflection_smul,
        R.reflection_apply,map_sub,map_smul H (R.coroot' i z),hH,smul_eq_mul,mul_one]
    · apply LinearMap.ext
      exact fun _ ↦ rfl
  have hmem : s * w ∈ W := by
    change Q (fun y ↦ f (splitPull R (s * w) y))
    simp only [splitPull_mul]
    exact hs i F hw
  have hle : (f (splitPull R (s * w) (H,0))).re ≤ (F (H,0)).re :=
    hmax ⟨s*w,hmem⟩
  rw [splitPull_mul,he] at hle
  change (F (H - R.coroot' i,0)).re ≤ _ at hle
  rw [ha F hw,Complex.sub_re] at hle
  change 0 ≤ (F (R.coroot' i,0)).re
  linarith only [hle]

end Langlands.RealCoveringGroups.StandardIntegral
