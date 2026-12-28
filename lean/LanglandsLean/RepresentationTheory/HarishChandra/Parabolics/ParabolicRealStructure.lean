import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedNilradical

/-! # Real structure of a graded parabolic -/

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

variable {S : g →ₗ⋆[ℂ] g} {D : l →ₗ⋆[ℂ] l}

/-- A conjugate-linear bracket map fixing the grading preserves the radical.

Blueprint: harish_chandra.parabolic_real_structure
-/
theorem Opposite.conjugates_radical (ho : Opposite A B a)
    (hb : ∀ X Y, S ⁅X,Y⁆ = ⁅S X,S Y⁆) (ha : S (e.b a) = e.b a)
    (X : p) (hx : A.r X = 0) : ∃ Y, S (A.j X) = A.j Y ∧ A.r Y = 0 := by
  let W := Submodule.span ℂ (A.positiveDirections a)
  have h : W ≤ W.comap S := by
    apply Submodule.span_le.mpr
    intro Z hZ
    obtain ⟨c,hc,he⟩ := A.positive_eigen a Z hZ
    change S Z ∈ Submodule.span ℂ (A.positiveDirections a)
    rw [ho.graded_nilradical]
    refine Submodule.mem_iSup_of_mem (c : ℂ) (Submodule.mem_iSup_of_mem
      (show (c : ℂ) ∈ {z : ℂ | 0 < z.re} from hc) ?_)
    have he' := congrArg S he
    rw [hb,ha,map_smulₛₗ,Complex.conj_ofReal] at he'
    exact End.mem_eigenspace_iff.mpr he'
  unfold W at h
  rw [← ho.radical_range] at h
  obtain ⟨Y,hY⟩ := h (show A.j X ∈ LinearMap.range
    (A.j.toLinearMap.comp A.r.ker.toSubmodule.subtype) from ⟨⟨X,hx⟩,rfl⟩)
  exact ⟨Y.val,hY.symm,Y.property⟩

/-- Preservation of the parabolic and commutation with the Levi projection.

Blueprint: harish_chandra.parabolic_real_structure
-/
theorem Opposite.conjugates_parabolic (ho : Opposite A B a)
    (hb : ∀ X Y, S ⁅X,Y⁆ = ⁅S X,S Y⁆) (ha : S (e.b a) = e.b a)
    (he : ∀ X, S (e.b X) = e.b (D X)) (X : p) :
    ∃ Y, S (A.j X) = A.j Y ∧ A.r Y = D (A.r X) := by
  obtain ⟨Z,hZ,hz⟩ := ho.conjugates_radical hb ha (X - A.t (A.r X))
    (by rw [map_sub,A.rt,sub_self])
  rw [map_sub,A.jt,map_sub,he] at hZ
  exact ⟨Z + A.t (D (A.r X)),by rw [map_add,A.jt,← hZ,sub_add_cancel],
    by rw [map_add,hz,A.rt,zero_add]⟩

end Langlands.HarishChandra.Parabolic
