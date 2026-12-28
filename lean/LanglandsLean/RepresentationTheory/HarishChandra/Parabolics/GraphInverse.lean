import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.InverseParabolic

/-! # Inverse images of parabolics by composition of graphs -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic


variable {K H C g p q b l m : Type*} [Group K] [Group H] [Group C]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing b] [LieAlgebra ℂ b] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {e : PairEmbedding Q P} {e' : PairEmbedding M Q}
  {U : Splitting e₀ p} {A : Splitting e q} {B : Splitting e' b}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000 in
/-- Equality of the composed graphs supplies both Lie homomorphisms and the inverse image.

Blueprint: harish_chandra.graph_inverse
-/
theorem inverse_of_graph (hi : e₀.i = e.i.comp e'.i)
    (h : ∀ X Y, (∃ Z, U.j Z = X ∧ U.r Z = Y) ↔
      ∃ V W, A.j V = X ∧ A.r V = B.j W ∧ B.r W = Y) : IsInverseParabolic U A B := by
  have he (Z : p) := (h _ _).mp ⟨Z,rfl,rfl⟩
  choose c s hc hs hr using he
  let C : p →ₗ⁅ℂ⁆ q :=
    { toFun := c
      map_add' := fun x y ↦ A.injective (by rw [hc,map_add,map_add,hc,hc])
      map_smul' := fun t x ↦ A.injective (by
        change A.j (c (t • x)) = A.j (t • c x)
        rw [hc,map_smul,map_smul,hc])
      map_lie' := fun {x y} ↦ A.injective (by rw [hc,A.j.map_lie,hc,hc,U.j.map_lie]) }
  have hs' (Z) : B.j (s Z) = A.r (C Z) := (hs Z).symm
  let S : p →ₗ⁅ℂ⁆ b :=
    { toFun := s
      map_add' := fun x y ↦ B.injective (by rw [hs',map_add,map_add,map_add,hs',hs'])
      map_smul' := fun t x ↦ B.injective (by
        change B.j (s (t • x)) = B.j (t • s x)
        rw [hs',map_smul,map_smul,map_smul,hs'])
      map_lie' := fun {x y} ↦ B.injective (by
        rw [hs',B.j.map_lie,hs',hs',C.map_lie,A.r.map_lie]) }
  refine ⟨hi,C,S,LieHom.ext fun Z ↦ (hc Z).symm,LieHom.ext fun Z ↦ (hr Z).symm,hs,?_⟩
  rintro V ⟨W,hW⟩
  obtain ⟨Z,hZ,_⟩ := (h _ _).mpr ⟨V,W,rfl,hW.symm,rfl⟩
  exact ⟨Z,A.injective ((hc Z).trans hZ)⟩

end Langlands.HarishChandra.Parabolic
