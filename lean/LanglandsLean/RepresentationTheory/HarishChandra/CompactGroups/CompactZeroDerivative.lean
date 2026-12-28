import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CriticalFiber
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactTangentSum

/-! # Tangency to the common zero set of regular functions -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {K J I : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)

set_option maxHeartbeats 1900000 in
/-- A function vanishing at the common zeros has zero derivative in
each real direction annihilating the defining functions identically.

Blueprint: harish_chandra.compact_zero_derivative
-/
theorem CompactRealForm.zero_derivative {X : G.Lie} (hx : X ∈ Submodule.span ℝ (Set.range Z))
    (b : I → G.Coord) (h₀ : ∀ i, G.point 1 (b i) = 0) (hb : ∀ i, X.val (b i) = 0)
    (a : G.Coord) (ha : ∀ k, (∀ i, G.point (M.a k) (b i) = 0) → G.point (M.a k) a = 0) :
    G.tangent X a = 0 := by
  by_contra hn
  let f := (G.tangent X a)⁻¹ • a
  let r (u : G.Coord) (k : M.L) := G.point (M.a k) u
  have hr (u) : Continuous (r u) := M.continuous u
  have hz (k) (h : ∀ i, r (b i) k = 0) : r f k = 0 := by
    unfold r f
    rw [map_smul,ha k h,smul_zero]
  have hd : r (X.val f) 1 = 1 := by
    unfold r
    rw [map_one,G.point_one]
    change G.tangent X ((G.tangent X a)⁻¹ • a) = 1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn]
  let p (i : I) (k : M.L) := ‖r (b i) k‖ ^ 2
  let F (k : M.L) := (r f k).re - ((r (X.val f) k).re - 1)^2
  let D (k : M.L) := (r (X.val f) k).re -
    2 * ((r (X.val f) k).re - 1) * (r (X.val (X.val f)) k).re
  have hzero (i) : r (b i) 1 = 0 := by unfold r; rw [map_one,h₀]
  have hrc (u) : Continuous (fun k ↦ (r u k).re) := Complex.continuous_re.comp (hr u)
  have hF : Continuous F :=
    (hrc f).sub (((hrc _).sub continuous_const).pow 2)
  have hD : Continuous D := (hrc _).sub
    ((continuous_const.mul ((hrc _).sub continuous_const)).mul (hrc _))
  have hf : F 1 = 0 := by simp [F,hz 1 hzero,hd]
  have h (k : M.L) : ∃ c : ℝ → M.L, c 0 = k ∧ HasDerivAt (fun t ↦ F (c t)) (D k) 0 ∧
      ∀ i, HasDerivAt (fun t ↦ p i (c t)) 0 0 := by
    obtain ⟨c,hc,hg⟩ := M.tangent_span hx k
    have h' (u : G.Coord) : HasDerivAt (fun t ↦ (r u (c t)).re) (r (X.val u) k).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hg u)
    refine ⟨c,hc,?_,fun i ↦ ?_⟩
    · have h₁ := (h' f).sub (((h' (X.val f)).sub_const 1).pow 2)
      simpa only [hc,Nat.cast_ofNat,Nat.reduceSub,pow_one,F,D,Pi.sub_def,Pi.pow_def] using! h₁
    · have h₁ := (hg (b i)).norm_sq
      rw [hb,map_zero,inner_zero_right,mul_zero] at h₁
      exact h₁
  obtain ⟨k,hp,hk,hd'⟩ := critical_fiber 1 p F D (fun i ↦ (hr _).norm.pow 2)
    (fun _ _ ↦ sq_nonneg _) (fun i ↦ by simp [p,hzero]) hF hD hf h
  have hbk (i) : r (b i) k = 0 := by simpa [p] using hp i
  unfold F at hk
  rw [hz k hbk,Complex.zero_re] at hk
  have hh : (r (X.val f) k).re = 1 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (sub_nonneg.mp hk) (sq_nonneg _)))
  simp [D,hh] at hd'

end Langlands.HarishChandra.Jacquet
