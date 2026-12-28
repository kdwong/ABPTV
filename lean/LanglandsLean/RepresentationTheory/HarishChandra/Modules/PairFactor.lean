import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupFactor

/-! # Factorization of embeddings of pairs -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {K C H g m l : Type*} [Group K] [Group C] [Group H]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m] [LieRing l] [LieAlgebra ℂ l]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} {Q : HarishChandraPair H l}

/-- The closed embeddings factor when their Lie algebras and vanishing ideals are nested.

Blueprint: harish_chandra.pair_factor
-/
theorem PairEmbedding.factor (j : PairEmbedding Q P) (e : PairEmbedding M P)
    (hk : ∀ f, j.pull f = 0 → e.pull f = 0) (hl : ∀ X, ∃ Y, j.b Y = e.b X) :
    ∃ n : PairEmbedding M Q, e.i = j.i.comp n.i ∧ ∀ X, e.b X = j.b (n.b X) := by
  obtain ⟨a,ha,_,hd⟩ := j.toGroup.factor e.toGroup hk
  rw [j.toGroup_di,e.toGroup_di] at hd
  change e.i = j.i.comp a.i at ha
  choose f hf using hl
  let b : m →ₗ⁅ℂ⁆ l :=
    { toFun := f
      map_add' := fun X Y ↦ j.faithful (by rw [hf,map_add,map_add,hf,hf])
      map_smul' := fun c X ↦ j.faithful (by rw [hf,map_smul,map_smul,hf,RingHom.id_apply])
      map_lie' := fun {X Y} ↦ j.faithful (by rw [hf,j.b.map_lie,e.b.map_lie,hf,hf]) }
  have he (X) : j.b (b X) = e.b X := hf X
  let n : PairEmbedding M Q :=
    { i := a.i
      pull := a.pull
      point := a.point
      closed := a.closed
      b := b
      faithful := fun X Y h ↦ e.faithful (by rw [← he,← he,h])
      equivariant := fun k X ↦ j.faithful (by
        rw [← j.equivariant,he,he,← e.equivariant,ha,MonoidHom.comp_apply])
      di := a.di
      tangent := a.tangent
      compatible := fun Y ↦ j.faithful (by rw [← j.compatible,hd,e.compatible,he]) }
  exact ⟨n,ha,fun X ↦ (he X).symm⟩

end Langlands.HarishChandra
