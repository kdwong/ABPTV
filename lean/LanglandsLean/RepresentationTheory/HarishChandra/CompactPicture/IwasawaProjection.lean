import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IwasawaExpansion

/-! # Regular coefficients of the Iwasawa projections -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {K I J g : Type*} [Group K] [Fintype I] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {N : Set g} {H : I → g} {Z : J → P.group.Lie}

/-- Inverse matrix coefficients produce the Iwasawa expansion with a prescribed constant term.

Blueprint: harish_chandra.iwasawa_projection
-/
theorem iwasawa_projection (s : I → Dual ℂ g) (r : J → Dual ℂ g)
    (hs : ∀ W, ∃ V ∈ Submodule.span ℂ N, W =
      V + (∑ i, s i W • H i) - ∑ j, r j W • P.embedding (Z j)) (X Y : g) :
    ∃ b c, IsIwasawaExpansion P N H Z X Y b c ∧
      (∀ k i, P.group.point k (b i) = s i (P.adjoint k⁻¹ X - Y)) ∧
      ∀ k j, P.group.point k (c j) = r j (P.adjoint k⁻¹ X - Y) := by
  let F (q : Dual ℂ g) := inverseCoefficient P.rational q X - q Y • (1 : P.group.Coord)
  have hf (k : K) (q : Dual ℂ g) : P.group.point k (F q) = q (P.adjoint k⁻¹ X - Y) := by
    unfold F
    rw [map_sub,inverseCoefficient_point,map_smul,map_one,smul_eq_mul,
      mul_one,map_sub]
  refine ⟨fun i ↦ F (s i),fun j ↦ F (r j),?_,fun k i ↦ hf k _,fun k j ↦ hf k _⟩
  intro k
  obtain ⟨V,hV,he⟩ := hs (P.adjoint k⁻¹ X - Y)
  refine ⟨V,hV,?_⟩
  simp only [hf]
  rw [add_assoc,add_sub_assoc,← he,add_comm,sub_add_cancel]

/-- The coefficient matrix of the lifted directions is the identity at the identity.

Blueprint: harish_chandra.iwasawa_projection
-/
theorem iwasawa_transverse [DecidableEq J] (P : HarishChandraPair K g)
    (r : J → Dual ℂ g) (X : J → g) (hr : ∀ i j, r j (X i) = if i = j then 1 else 0)
    (C : Matrix J J P.group.Coord)
    (hC : ∀ i k j, P.group.point k (C i j) = r j (P.adjoint k⁻¹ (X i) - 0)) :
    P.group.point 1 C.det = 1 := by
  let ev := (P.group.point 1).toRingHom
  have hm : ev.mapMatrix C = 1 := by
    ext i j
    change P.group.point 1 (C i j) = _
    rw [hC,inv_one,map_one,Module.End.one_apply,sub_zero,hr,Matrix.one_apply]
  change ev C.det = 1
  rw [RingHom.map_det,hm,Matrix.det_one]

end Langlands.HarishChandra.Jacquet
