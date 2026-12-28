import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RealWallKernel
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanWallRank
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeSplitSquare

/-! # Construction of a wall direction from a real transverse element -/

noncomputable section

open TensorProduct Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic

variable {U H C l m : Type*} [AddCommGroup U] [Module ℝ U] [Group H] [Group C]
  [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {Q : HarishChandraPair H l} {M : HarishChandraPair C m} {n : PairEmbedding M Q}
  {J : U →ₗ[ℝ] m} {f : Dual ℝ U} {u : U}

variable {K g p q : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {P : HarishChandraPair K g} {j : PairEmbedding Q P}
  {B : Splitting n p} {B' : Splitting n q}

set_option maxHeartbeats 1900000 in
/-- The real transverse direction has positive squares and the required rank.

Blueprint: unitary_shimura.real_wall_direction
-/
theorem real_wall_direction [HasCentralRadical ℂ l] (hu : f u = 1)
    (hk : ∀ y, f y = 0 → ∀ Y : l, ⁅n.b (J y),Y⁆ = 0)
    (θ : l ≃ₗ⁅ℂ⁆ l) (hθ : ∀ U, θ (Q.embedding U) = Q.embedding U)
    (ha : ∀ y, θ (n.b (J y)) = -n.b (J y))
    (hs : ∀ X : m, ∃ Y ∈ derivedSeries ℂ m 1, ∃ Z z, X = Y + M.embedding Z + splitExtension J z)
    (hd : n.b (J u) ∈ derivedSeries ℂ l 1) (ho : Opposite B B' (J u))
    (hn : ∃ Y, B.r Y = 0 ∧ Y ≠ 0)
    (hg : ⊤ ≤ Submodule.span ℂ {Y : g | ∃ r : ℝ, ⁅j.b (n.b (J u)),Y⁆ = (r : ℂ) • Y}) :
    ∃ W : WallDirection j n (splitExtension J) (complexWall f), W.b = J u := by
  have := P.finite
  have ht := real_wall_kernel hu hk
  have hr := cartan_wall_rank θ hθ (real_cartan_extension θ ha) hs hd ht
  obtain ⟨q,hq,hq'⟩ := ho.positive_square hn
  obtain ⟨Y,hY,hY'⟩ := hn
  obtain ⟨X,hX⟩ := ho.radical_brackets Y hY
  have hX' : ⁅j.b (n.b (J u)),j.b X⁆ ≠ 0 := by
    rw [← j.b.map_lie,hX]
    intro he
    exact hY' (B.injective (j.faithful (he.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  obtain ⟨p,hp,hp'⟩ := positive_split_square _ hg ⟨j.b X,hX'⟩
  exact ⟨⟨J u,hd,ht,hr,cartan_wall_compact θ hθ (ha u),p,q,hp',hq',hp,hq⟩,rfl⟩

end Langlands.RealCoveringGroups.StandardIntegral
