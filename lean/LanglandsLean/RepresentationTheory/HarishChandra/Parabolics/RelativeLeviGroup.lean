import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLevi
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularParabolic

/-! # The compact group of the larger Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

universe w

variable {V K C g m : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {J : V →ₗ[ℝ] m} {f : Dual ℝ V}

namespace RelativeLevi

variable (L : RelativeLevi.{w} e₀ J f)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- All parameters in the wall give central elements of its Levi.

Blueprint: harish_chandra.relative_levi_group
-/
theorem kernel (v : V) (hv : f v = 0) (Y : L.l) : ⁅L.n.b (J v),Y⁆ = 0 := by
  have h := (L.centralizer (L.j.b Y)).mpr ⟨Y,rfl⟩ v hv
  rw [L.inclusion,← L.j.b.map_lie] at h
  exact L.j.faithful (h.trans (map_zero _).symm)

/-- The compact intersection descends into the larger Levi.

Blueprint: harish_chandra.relative_levi_group
-/
theorem inner_compact {p : Type*} [LieRing p] [LieAlgebra ℂ p]
    (A : Splitting e₀ p) (X : m) (U : L.Q.group.Lie) (he : L.n.b X = L.Q.embedding U) :
    ∃ Z, L.n.di Z = U := by
  obtain ⟨Z,hZ⟩ := A.compact_intersection X (L.j.di U)
    (by rw [L.inclusion,he,L.j.compatible])
  refine ⟨Z,L.j.differential_injective (P.injective ?_)⟩
  rw [L.j.compatible,L.n.compatible,← L.inclusion,← e₀.compatible,hZ]

/-- A transverse element and the base point have the same stabilizer inside the wall Levi.

Blueprint: harish_chandra.relative_levi_group
-/
theorem stabilizer {o u : V} (ho : f o = f u)
    (hs : ∀ k, P.adjoint k (e₀.b (J o)) = e₀.b (J o) → ∃ h, k = e₀.i h)
    (k : L.H) (hk : L.Q.adjoint k (L.n.b (J u)) = L.n.b (J u)) :
    ∃ h, k = L.n.i h := by
  have he := L.fixed k (o-u) (by rw [map_sub,ho,sub_self])
  rw [map_sub,map_sub,map_sub,hk,sub_left_inj] at he
  obtain ⟨h,hh⟩ := hs (L.j.i k) (by rw [L.inclusion,L.j.equivariant,he])
  rw [L.group] at hh
  exact ⟨h,L.j.injective hh⟩

end RelativeLevi

end Langlands.HarishChandra.Parabolic
