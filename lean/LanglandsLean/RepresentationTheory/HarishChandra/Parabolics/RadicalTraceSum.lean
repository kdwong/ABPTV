import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetRoots
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.NilradicalHalfSum
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.TraceDirectSum

/-! # Restriction of a minimal parabolic half trace -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Positive homogeneous directions span the embedded kernel of the Levi projection.

Blueprint: harish_chandra.radical_trace_sum
-/
theorem Opposite.radical_range (ho : Opposite A B a) :
    LinearMap.range (A.j.toLinearMap.comp A.r.ker.toSubmodule.subtype) =
      Submodule.span ℂ (A.positiveDirections a) := by
  apply le_antisymm
  · have h : LinearMap.ker A.r.toLinearMap ≤
        (Submodule.span ℂ (A.positiveDirections a)).comap A.j.toLinearMap :=
      ho.positive.trans (Submodule.span_le.mpr fun Y hY ↦ Submodule.subset_span ⟨Y,hY,rfl⟩)
    rintro _ ⟨v,rfl⟩
    exact h v.property
  · apply Submodule.span_le.mpr
    rintro _ ⟨Y,⟨hY,_⟩,rfl⟩
    exact ⟨⟨Y,hY⟩,rfl⟩

variable {H₀ l₀ p₀ : Type*} [Group H₀] [LieRing l₀] [LieAlgebra ℂ l₀]
  [LieRing p₀] [LieAlgebra ℂ p₀] {Q₀ : HarishChandraPair H₀ l₀} {e₀ : PairEmbedding Q₀ P}

set_option maxHeartbeats 1550000 in
/-- The minimal half trace is the sum of the parabolic and Levi half traces.

Blueprint: harish_chandra.radical_trace_sum
-/
theorem Opposite.minimal_half_trace (ho : Opposite A B a) (D : Splitting e₀ p₀)
    (N : Set l) (Z : l) (Y : l₀) (hZ : e₀.b Y = e.b Z)
    (hi : LinearMap.range (D.j.toLinearMap.comp D.r.ker.toSubmodule.subtype) =
      Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))
    (T : End ℂ (Submodule.span ℂ N)) (hT : ∀ v, (T v).val = ⁅Z,v.val⁆) :
    halfTrace D.r (D.t Y) = halfTrace A.r (A.t Z) +
      (1 / 2 : ℂ) * LinearMap.trace ℂ (Submodule.span ℂ N) T := by
  have := P.finite
  have := Q.finite
  let j := A.j.toLinearMap.comp A.r.ker.toSubmodule.subtype
  let k := e.b.toLinearMap.comp (Submodule.span ℂ N).subtype
  let m := D.j.toLinearMap.comp D.r.ker.toSubmodule.subtype
  have hj : Function.Injective j := A.injective.comp Subtype.val_injective
  have hk : Function.Injective k := e.faithful.comp Subtype.val_injective
  have hm : Function.Injective m := D.injective.comp Subtype.val_injective
  have : Module.Finite ℂ A.r.ker := Module.Finite.of_injective j hj
  have h₀ (v : A.r.ker) (w : Submodule.span ℂ N) (h : j v = k w) : j v = 0 := by
    have he : v.val = A.t w.val := A.injective (h.trans (A.jt w.val).symm)
    have hw : w.val = 0 := (A.rt w.val).symm.trans ((congrArg A.r he.symm).trans v.property)
    exact h.trans (show e.b w.val = 0 by rw [hw,map_zero])
  have h : LinearMap.range m = LinearMap.range j ⊔ LinearMap.range k := by
    have hK : LinearMap.range k = Submodule.span ℂ (e.b '' N) := by
      unfold k
      rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_span]
      rfl
    exact hi.trans ((Submodule.span_union _ _).trans (congrArg₂ (· ⊔ ·)
      ho.radical_range.symm hK.symm))
  have ht := trace_direct_sum j k m hj hk hm h₀ h (LieModule.toEnd ℂ p A.r.ker (A.t Z))
    T (LieModule.toEnd ℂ p₀ D.r.ker (D.t Y)) (ad ℂ g (e.b Z))
    (fun v ↦ (A.j.map_lie (A.t Z) v.val).trans (by rw [A.jt]; rfl))
    (fun w ↦ (congrArg e.b (hT w)).trans (e.b.map_lie Z w.val))
    (fun u ↦ (D.j.map_lie (D.t Y) u.val).trans (by rw [D.jt,hZ]; rfl))
  exact (congrArg ((1 / 2 : ℂ) * ·) ht).trans (mul_add _ _ _)

end Langlands.HarishChandra.Parabolic
