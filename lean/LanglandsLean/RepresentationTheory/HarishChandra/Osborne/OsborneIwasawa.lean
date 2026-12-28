import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneOrthogonal
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.JointDiagonal

/-! # Osborne's lemma for an infinitesimal Iwasawa decomposition -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  [HasCentralRadical ℂ g] {u : Type*} [LieRing u] [LieAlgebra ℂ u] (i : u →ₗ⁅ℂ⁆ g)

set_option quotPrecheck false
local notation "L₀" => (LinearMap.range i.toLinearMap ⊔ LinearMap.range P.embedding.toLinearMap ⊔
  P.adjoint.invariants)

set_option maxHeartbeats 1700000 in
/-- Every Harish-Chandra module has a good filtration for the
nilradical of a minimal Iwasawa decomposition.

Blueprint: harish_chandra.osborne_iwasawa
-/
theorem good_iwasawa (h : IsHarishChandraModule P ρ σ) (a : Submodule ℂ g)
    (hz : ∀ Z ∈ center ℂ g, Z ∈ L₀)
    (hs : ∀ X, ∃ (Y : u) (Z : P.group.Lie) (A : g), A ∈ a ∧ X = i Y + P.embedding Z + A)
    (hk : ∀ A ∈ a, ∀ Z, killingForm ℂ g A (P.embedding Z) = 0)
    (hu : ∀ A ∈ a, ∀ Y, killingForm ℂ g A (i Y) = 0)
    (hc : ∀ A ∈ a, ∀ D ∈ a, ⁅A,D⁆ = 0)
    (ht : ∀ A ∈ a, (ad ℂ g A).IsSemisimple) :
    HasGoodFiltration σ i := by
  classical
  have := P.finite
  have hcen (Z : g) (hZ : ∀ X, killingForm ℂ g Z X = 0) : Z ∈ center ℂ g := by
    rw [← radical_eq_center]
    exact killingCompl_top_le_radical ℂ g ((LieIdeal.mem_killingCompl ℂ g ⊤).mpr fun X _ ↦
      (LieModule.traceForm_comm ℂ g g X Z).trans (hZ X))
  have hd (A D : a) : Commute (ad ℂ g A.val) (ad ℂ g D.val) := by
    have hh := (ad ℂ g).map_lie A.val D.val
    rw [hc _ A.property _ D.property,map_zero] at hh
    exact sub_eq_zero.mp hh.symm
  obtain ⟨S,e,he⟩ := joint_diagonal (fun A : a ↦ ad ℂ g A.val) hd (fun A ↦ ht _ A.property)
  have : Finite S := Module.Finite.finite_basis e
  let _ := Fintype.ofFinite S
  refine good_of_diagonal i e h (fun Z hZ ↦ hz Z
    (hcen Z (fun X ↦ LinearMap.congr_fun (show killingForm ℂ g Z = 0 from hZ) X))) ?_
  intro X hX j l hj
  obtain ⟨Y,Z,A,hA,heq⟩ := hs X
  have horth (B : g) (hB : B ∈ a) (Y' : u) (Z' : P.group.Lie) :
      killingForm ℂ g B (i Y' + P.embedding Z') = 0 := by
    rw [map_add,hu B hB,hk B hB,add_zero]
  have hc' : i Y + P.embedding Z ∈ center ℂ g := by
    refine hcen _ fun D ↦ ?_
    obtain ⟨Y',Z',B,hB,rfl⟩ := hs D
    have hh := hX (i Y' + P.embedding Z') (Submodule.mem_sup_left
      (Submodule.add_mem_sup ⟨Y',rfl⟩ ⟨Z',rfl⟩))
    rw [heq,map_add (killingForm ℂ g),LinearMap.add_apply,horth A hA,add_zero] at hh
    rw [map_add,hh,zero_add]
    exact (LieModule.traceForm_comm ℂ g g _ _).trans (horth B hB Y Z)
  have haz : ad ℂ g (i Y + P.embedding Z) = 0 := by
    rw [← LieHom.mem_ker,ad_ker_eq_self_module_ker,self_module_ker_eq_center]
    exact hc'
  obtain ⟨c,hc₀⟩ := he ⟨A,hA⟩ l
  change ad ℂ g A (e l) = c • e l at hc₀
  rw [heq,map_add,haz,zero_add,LinearMap.toMatrix_apply,hc₀,map_smul,e.repr_self,
    Finsupp.smul_apply,Finsupp.single_eq_of_ne hj,smul_zero]

/-- Every Harish-Chandra module is finitely generated over the
nilradical of a minimal Iwasawa decomposition.

Blueprint: harish_chandra.osborne_iwasawa
-/
theorem finite_iwasawa (h : IsHarishChandraModule P ρ σ) (a : Submodule ℂ g)
    (hz : ∀ Z ∈ center ℂ g, Z ∈ L₀)
    (hs : ∀ X, ∃ (Y : u) (Z : P.group.Lie) (A : g), A ∈ a ∧ X = i Y + P.embedding Z + A)
    (hk : ∀ A ∈ a, ∀ Z, killingForm ℂ g A (P.embedding Z) = 0)
    (hu : ∀ A ∈ a, ∀ Y, killingForm ℂ g A (i Y) = 0)
    (hc : ∀ A ∈ a, ∀ D ∈ a, ⁅A,D⁆ = 0)
    (ht : ∀ A ∈ a, (ad ℂ g A).IsSemisimple) :
    IsFinitelyGeneratedLieAction (σ.comp i) := by
  have := P.finite
  exact (good_iwasawa i h a hz hs hk hu hc ht).finite

end Langlands.HarishChandra.Osborne
