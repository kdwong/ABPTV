import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IwasawaExpansion

/-! # A relative invariant from a finite-dimensional determinant weight -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J K V g : Type*} [Fintype I] [Fintype J] [Group K]
  [AddCommGroup V] [Module ℂ V] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {H : I → g} {Z : J → P.group.Lie} {N : Set g} {X Y : g} {χ : ℂ} {μ : I → ℂ}
  {b : I → P.group.Coord} {c : J → P.group.Coord}

variable {a : g} {X₀ : J → g} {B : J → I → P.group.Coord}
    {C : Matrix J J P.group.Coord}

universe w

/-- An extremal vector and its coordinate in a finite-dimensional module.

Blueprint: harish_chandra.extremal_pair
-/
structure ExtremalPair (P : HarishChandraPair K g) (N : Set g) (H : I → g)
    (a : g) (X : J → g) where
  W : Type w
  [add : AddCommGroup W]
  [mod : Module ℂ W]
  [finite : Module.Finite ℂ W]
  ρ : Representation ℂ K W
  σ : g →ₗ⁅ℂ⁆ End ℂ W
  compatible : IsGKModule P ρ σ
  v : W
  l : Dual ℂ W
  normalized : l v = 1
  η : I → ℂ
  positive : ∀ i, 0 < (η i).re
  scalar : ℂ
  character : J → ℂ
  radical : ∀ U ∈ N, ∀ y, l (σ U y) = 0
  split : ∀ i y, l (σ (H i) y) = η i • l y
  ordinary : ∀ y, l (σ a y) = scalar • l y
  weight : σ a v = scalar • v
  opposite : ∀ j, σ (X j) v = character j • v

attribute [instance] ExtremalPair.add ExtremalPair.mod ExtremalPair.finite

set_option maxHeartbeats 1000000 in
/-- The coefficient defining the regular weight needs no division on the group.

Blueprint: harish_chandra.extremal_coefficient
-/
theorem ExtremalPair.coefficient (E : ExtremalPair P N H a X₀)
    (ha : IsIwasawaExpansion P N H Z a a b c)
    (hX : ∀ i, IsIwasawaExpansion P N H Z (X₀ i) 0 (B i) (C i)) :
    ∃ d : P.group.Coord, P.group.point 1 d = 1 ∧
      regularField (fun j ↦ (Z j).val) c d = -splitCoefficient b E.η * d ∧
      ∀ i, ∃ t, regularField (fun j ↦ (Z j).val) (C i) d = t * d := by
  let F := inverseCoefficient E.compatible.1 E.l
  let d := F E.v
  refine ⟨d,?_,?_,?_⟩
  · unfold d F
    rw [inverseCoefficient_point, inv_one,map_one,End.one_apply,E.normalized]
  · have he := ha.action E.compatible E.l E.radical E.ordinary E.split E.v
    rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,E.weight,sub_self,map_zero] at he
    change 0 = splitCoefficient b E.η * d + regularField (fun j ↦ (Z j).val) c d at he
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_right he.symm
  intro i
  refine ⟨algebraMap ℂ P.group.Coord (E.character i) - splitCoefficient (B i) E.η,?_⟩
  have he := (hX i).action E.compatible E.l E.radical
    (χ := 0) (fun y ↦ by rw [map_zero,LinearMap.zero_apply,map_zero,zero_smul]) E.split E.v
  rw [zero_smul,sub_zero,E.opposite,map_smul,Algebra.smul_def] at he
  change algebraMap ℂ P.group.Coord (E.character i) * d = splitCoefficient (B i) E.η * d +
    regularField (fun j ↦ (Z j).val) (C i) d at he
  rw [sub_mul,he,add_sub_cancel_left]

end Langlands.HarishChandra.Jacquet
