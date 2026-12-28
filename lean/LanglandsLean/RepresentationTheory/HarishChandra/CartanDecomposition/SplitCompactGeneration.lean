import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePart
import Mathlib.Tactic.Abel

/-! # Generation by the split subspace and the compact algebra -/

noncomputable section

open Module LieAlgebra
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Parabolic

variable (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
  {H : g} (ht : θ H = -H) (S : Set g)
  (hs : ∀ X, ∃ Y ∈ Submodule.span ℂ S, ∃ Z ∈ positivePart H, ∃ W, θ W = W ∧ X = Y + Z + W)

include hi ht hs

/-- Adjoint stability under one regular element suffices.

Blueprint: harish_chandra.split_compact_generation
-/
theorem split_compact_generation (V : Submodule ℂ g)
    (hv : ∀ x ∈ S, x ∈ V) (hk : ∀ x, θ x = x → x ∈ V)
    (ha : ∀ x ∈ V, ⁅H,x⁆ ∈ V) : V = ⊤ := by
  have h₁ : Submodule.span ℂ S ≤ V := Submodule.span_le.mpr hv
  have h₂ : positivePart H ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨r,hr,he⟩
    have hm := hk (x + θ x) (by rw [map_add,hi,add_comm])
    have hl : ⁅H,θ x⁆ = -((r : ℂ) • θ x) := by
      have hl' := congrArg θ he
      rw [θ.map_lie,ht,neg_lie,map_smul,neg_eq_iff_eq_neg] at hl'
      exact hl'
    have hh := ha _ hm
    rw [lie_add,he,hl,← sub_eq_add_neg,← smul_sub] at hh
    have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hp := V.add_mem hm ((V.smul_mem_iff hn).mp hh)
    rw [show x + θ x + (x - θ x) = (2 : ℂ) • x by rw [two_smul];abel] at hp
    exact (V.smul_mem_iff two_ne_zero).mp hp
  refine top_unique fun x _ ↦ ?_
  obtain ⟨y,hy,z,hz,w,hw,rfl⟩ := hs x
  exact V.add_mem (V.add_mem (h₁ hy) (h₂ hz)) (hk w hw)

/-- Commutation with conjugation can be verified on the compact and split directions.

Blueprint: harish_chandra.split_compact_generation
-/
theorem commute_on_split_compact (hH : H ∈ S) (T : End ℂ g)
    (hT : ∀ x y, T ⁅x,y⁆ = ⁅T x,T y⁆)
    (σ : g →ₗ⋆[ℂ] g) (hb : ∀ x y, σ ⁅x,y⁆ = ⁅σ x,σ y⁆)
    (h₁ : ∀ x ∈ S, σ (T x) = T (σ x))
    (U : Set g) (hu : ∀ x, θ x = x → x ∈ Submodule.span ℂ U)
    (h₂ : ∀ x ∈ U, σ (T x) = T (σ x)) :
    ∀ x, σ (T x) = T (σ x) := by
  let f : g →ₗ⋆[ℂ] g := σ.comp T - T.comp σ
  have hf (x) : x ∈ LinearMap.ker f ↔ σ (T x) = T (σ x) :=
    (LinearMap.mem_ker).trans sub_eq_zero
  have hu' : Submodule.span ℂ U ≤ LinearMap.ker f :=
    Submodule.span_le.mpr fun x hx ↦ (hf x).mpr (h₂ x hx)
  have he : LinearMap.ker f = ⊤ :=
    split_compact_generation θ hi ht S hs _ (fun x hx ↦ (hf x).mpr (h₁ x hx))
      (fun x hx ↦ hu' (hu x hx)) (fun x hx ↦ (hf _).mpr (by
        rw [hT,hb,hb,hT,h₁ H hH,(hf x).mp hx]))
  exact fun x ↦ (hf x).mp (by rw [he];exact Submodule.mem_top)

end Langlands.HarishChandra.Jacquet
