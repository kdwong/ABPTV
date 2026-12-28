import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.PositiveTests
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.ExtremeEigenvector

/-! # Extremal Cartan forms in an invariant subspace -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra LieModule

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s V : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [AddCommGroup V] [Module ℂ V] (t : LieSubalgebra ℂ s) [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- A nonzero invariant subspace of finite dimension in the dual contains
a Cartan eigenform vanishing on the positive algebra.

Blueprint: harish_chandra.cartan_forms
-/
theorem cartan_form (H : t) (σ : s →ₗ⁅ℂ⁆ End ℂ V)
    (W : Submodule ℂ (Dual ℂ V)) [Module.Finite ℂ W]
    (hn : ∃ f ∈ W, f ≠ 0) (ht : ∀ X : t, ∀ f ∈ W, (σ X).dualMap f ∈ W)
    (hp : ∀ X : positiveRootSubalgebra t H, ∀ f ∈ W, (σ X).dualMap f ∈ W) :
    ∃ (f : Dual ℂ V) (χ : t →ₗ⁅ℂ⁆ ℂ), f ∈ W ∧ f ≠ 0 ∧
      (∀ X : positiveRootSubalgebra t H, ∀ v, f (σ X v) = 0) ∧
      ∀ X : t, ∀ v, f (σ X v) = χ X • f v := by
  obtain ⟨f,_,hw,hf,_,hm⟩ := Osborne.extreme_eigenvector _ W hn (ht H)
  let N := positiveRootSubalgebra t H
  have hf' (X : N) : (σ X).dualMap f = 0 := by
    refine LinearMap.ext fun v ↦ ?_
    let F := f.comp ((LinearMap.applyₗ v).comp σ.toLinearMap)
    refine positive_tests t H F (fun Y c hc he ↦ ?_) X
    refine LinearMap.congr_fun (hm (σ Y).dualMap c hc (hp Y)
      (fun b ↦ LinearMap.ext fun w ↦ ?_)) v
    change b (σ H (σ Y w)) - b (σ Y (σ H w)) = c • b (σ Y w)
    have hb := congrArg σ he
    rw [σ.map_lie,LieRing.of_associative_ring_bracket,map_smul] at hb
    rw [← map_sub,show σ H (σ Y w) - σ Y (σ H w) = c • σ Y w from
      LinearMap.congr_fun hb w,map_smul]
  let L := W ⊓ ⨅ Y : N, LinearMap.ker (σ Y).dualMap
  have : Module.Finite ℂ L := Submodule.finiteDimensional_of_le (show L ≤ W from inf_le_left)
  have he (a : Dual ℂ V) (ha : a ∈ L) (Y : N) (w) : a (σ Y w) = 0 :=
    LinearMap.congr_fun (show (σ Y).dualMap a = 0 from ((Submodule.mem_iInf _).mp ha.2 Y)) w
  have hl (X : t) (a : Dual ℂ V) (ha : a ∈ L) : (σ X).dualMap a ∈ L := by
    refine ⟨ht X a ha.1,(Submodule.mem_iInf _).mpr fun Y ↦ LinearMap.ext fun v ↦ ?_⟩
    have hy : ⁅(X : s),(Y : s)⁆ ∈ N := by
      let S := ⨆ b : Dual ℂ t, ⨆ (_ : 0 < (b H).re), rootSpace t (b : t → ℂ)
      change ⁅X,(Y : s)⁆ ∈ S
      exact S.lie_mem (x := X) Y.property
    have hz := he a ha ⟨_,hy⟩ v
    change a (σ ⁅(X : s),(Y : s)⁆ v) = 0 at hz
    rw [σ.map_lie,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
      End.mul_apply,End.mul_apply,map_sub,he a ha Y,sub_zero] at hz
    exact hz
  obtain ⟨g,hg,h₀,hχ⟩ := common_vector (fun X : t ↦ (σ X).dualMap)
    (fun X Y a ↦ LinearMap.ext fun v ↦ congrArg a (cartan_commute t σ Y X v)) L
    ⟨f,⟨hw,(Submodule.mem_iInf _).mpr fun Y ↦ hf' Y⟩,hf⟩ hl
  obtain ⟨χ,hχ'⟩ := cartan_character t σ g h₀ (fun X ↦ by
    obtain ⟨c,hc⟩ := hχ X
    exact ⟨c,fun v ↦ LinearMap.congr_fun hc v⟩)
  exact ⟨g,χ,hg.1,h₀,he g hg,hχ'⟩

end Langlands.HarishChandra.Jacquet
