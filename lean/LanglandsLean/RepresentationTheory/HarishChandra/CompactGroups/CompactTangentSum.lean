import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Addition of velocities on a compact real form -/

noncomputable section

open Module Langlands.RealCoveringGroups
open scoped TensorProduct

namespace Langlands.HarishChandra.Jacquet

variable {K J : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1400000 in
/-- The product of two curves at the identity adds their velocities.

Blueprint: harish_chandra.compact_tangent_sum
-/
theorem curve_product_derivative {x y : ℝ → K} (hx : x 0 = 1) (hy : y 0 = 1)
    {X Y : G.Lie} (ha : ∀ f, HasDerivAt (fun t ↦ G.point (x t) f) (G.tangent X f) 0)
    (hb : ∀ f, HasDerivAt (fun t ↦ G.point (y t) f) (G.tangent Y f) 0)
    (f : G.Coord) :
    HasDerivAt (fun t ↦ G.point (x t * y t) f) (G.tangent (X+Y) f) 0 := by
  let F (p : G.Coord ⊗[ℂ] G.Coord) (u v : K) :=
    G.point u (TensorProduct.rid ℂ G.Coord ((G.point v).toLinearMap.lTensor G.Coord p))
  have h (p : G.Coord ⊗[ℂ] G.Coord) : ∃ a b : ℂ,
      HasDerivAt (fun t ↦ F p (x t) 1) a 0 ∧
      HasDerivAt (fun t ↦ F p 1 (y t)) b 0 ∧
      HasDerivAt (fun t ↦ F p (x t) (y t)) (a+b) 0 := by
    induction p using TensorProduct.induction_on with
    | zero =>
      refine ⟨0,0,?_⟩
      simp only [F,map_zero,add_zero]
      exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
    | add u v hu hv =>
      obtain ⟨a,b,ha,hb,hc⟩ := hu
      obtain ⟨d,e,hd,he,hf⟩ := hv
      refine ⟨a+d,b+e,?_⟩
      simp only [F,map_add]
      rw [add_add_add_comm]
      exact ⟨ha.add hd,hb.add he,hc.add hf⟩
    | tmul u v =>
      have he (k l : K) : F (u ⊗ₜ[ℂ] v) k l = G.point k u * G.point l v := by
        simp only [F,LinearMap.lTensor_tmul,TensorProduct.rid_tmul,map_smul,
          AlgHom.toLinearMap_apply,smul_eq_mul,mul_comm]
      simp only [he]
      exact ⟨_,_,(ha u).mul_const _,(hb v).const_mul _,by
        have hd := (ha u).mul (hb v)
        simp only [hx,hy] at hd
        exact hd⟩
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h (Coalgebra.comul (R := ℂ) f)
  simp only [F,← G.point_mul,mul_one,one_mul] at h₁ h₂ h₃
  have he : G.tangent (X+Y) f = a+b := by
    rw [h₁.unique (ha f),h₂.unique (hb f)]
    change Coalgebra.counit (R := ℂ) (X.val f + Y.val f) = _
    rw [map_add]
    rfl
  rw [he]
  exact h₃

variable (M : CompactRealForm G Z)

set_option maxHeartbeats 1600000 in
/-- Every real linear combination is tangent to a curve through any compact point.

Blueprint: harish_chandra.compact_tangent_sum
-/
theorem CompactRealForm.tangent_span {D : G.Lie} (hd : D ∈ Submodule.span ℝ (Set.range Z))
    (k : M.L) : ∃ γ : ℝ → M.L, γ 0 = k ∧ ∀ f,
      HasDerivAt (fun t ↦ G.point (M.a (γ t)) f) (G.point (M.a k) (D.val f)) 0 := by
  have h : ∃ γ : ℝ → M.L, γ 0 = 1 ∧ ∀ f,
      HasDerivAt (fun t ↦ G.point (M.a (γ t)) f) (G.tangent D f) 0 := by
    induction hd using Submodule.span_induction with
    | mem _ hu =>
      obtain ⟨j,rfl⟩ := hu
      obtain ⟨γ,hγ,h⟩ := M.paths.tangent 1 j
      refine ⟨γ,hγ,fun f ↦ ?_⟩
      have hf := h f
      change HasDerivAt _ (G.point (M.a 1) ((Z j).val f)) 0 at hf
      rw [map_one,G.point_one] at hf
      exact hf
    | zero =>
      refine ⟨fun _ ↦ 1,rfl,fun f ↦ ?_⟩
      change HasDerivAt _ (Coalgebra.counit (R := ℂ) (0 : G.Coord)) _
      rw [map_zero]
      exact hasDerivAt_const _ _
    | add X Y _ _ hu hv =>
      obtain ⟨x,hx,ha⟩ := hu
      obtain ⟨y,hy,hb⟩ := hv
      refine ⟨fun t ↦ x t * y t,by simp only [hx,hy,mul_one],fun f ↦ ?_⟩
      simp only [map_mul]
      exact curve_product_derivative (x := fun t ↦ M.a (x t)) (y := fun t ↦ M.a (y t))
        (by rw [hx,map_one]) (by rw [hy,map_one]) ha hb f
    | smul c X _ hu =>
      obtain ⟨x,hx,ha⟩ := hu
      refine ⟨fun t ↦ x (c*t),by simp only [mul_zero,hx],fun f ↦ ?_⟩
      have he : G.tangent (c • X) f = c • G.tangent X f := by
        rw [← Complex.coe_smul]
        change Coalgebra.counit (R := ℂ) ((c : ℂ) • X.val f) = _
        rw [map_smul,Complex.coe_smul]
        rfl
      rw [he]
      have ht := (hasDerivAt_id' (0 : ℝ)).const_mul c
      rw [mul_one] at ht
      exact HasDerivAt.scomp (0 : ℝ) (by rw [mul_zero]; exact ha f) ht
  obtain ⟨γ,hγ,hh⟩ := h
  refine ⟨fun t ↦ k * γ t,by simp only [hγ,mul_one],fun f ↦ ?_⟩
  obtain ⟨g,hg,he⟩ := Orbit.invariant_value G D f (M.a k)
  simpa only [hg,he,map_mul] using hh g

end Langlands.HarishChandra.Jacquet
