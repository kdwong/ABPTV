import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom

/-! # Finite generators for the joint action -/

noncomputable section

open Langlands.RealCoveringGroups UniversalEnvelopingAlgebra

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Any prescribed vector may be included in a finite generating set.

Blueprint: harish_chandra.word_generators
-/
theorem word_generators (h : IsFinitelyGeneratedLieAction σ) (v : V) :
    ∃ F : Finset V, v ∈ F ∧ Submodule.span ℂ
      (Set.range fun a : FreeMonoid (K ⊕ g) × F ↦ joint ρ σ a.1 a.2.val) = ⊤ := by
  classical
  let R := UniversalEnvelopingAlgebra ℂ g
  let := Module.compHom V (lift ℂ σ).toRingHom
  have : IsScalarTower ℂ R V :=
    ⟨fun c a u ↦ LinearMap.congr_fun (map_smul (lift ℂ σ) c a) u⟩
  obtain ⟨s, hs⟩ := Module.finite_def.mp (show Module.Finite R V from h)
  let F := insert v s
  let W := Submodule.span ℂ
    (Set.range fun a : FreeMonoid (K ⊕ g) × F ↦ joint ρ σ a.1 a.2.val)
  have hg (X : g) (w : V) (hw : w ∈ W) : ι ℂ X • w ∈ W := by
    change lift ℂ σ (ι ℂ X) w ∈ W
    rw [lift_ι_apply]
    change w ∈ Submodule.span ℂ _ at hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨d,i⟩, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨FreeMonoid.of (.inr X) * d, i⟩, ?_⟩
      dsimp only
      rw [map_mul, Module.End.mul_apply]
      rfl
    | zero => rw [map_zero]; exact W.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact W.smul_mem _ ha
  refine ⟨F, Finset.mem_insert_self _ _, top_unique fun w htop ↦ ?_⟩
  clear htop
  have hw : w ∈ Submodule.span R (s : Set V) := hs.symm ▸ Submodule.mem_top
  change w ∈ W
  induction hw using Submodule.span_induction with
  | mem y hy =>
    refine Submodule.subset_span ⟨⟨1, ⟨y, Finset.mem_insert_of_mem hy⟩⟩, ?_⟩
    exact LinearMap.congr_fun (map_one (joint ρ σ)) y
  | zero => exact W.zero_mem
  | add a b _ _ ha hb => exact W.add_mem ha hb
  | smul c a _ ha =>
    exact TauCeti.UniversalEnvelopingAlgebra.smul_mem_of_forall_ι_smul_mem hg c a ha

end Langlands.HarishChandra
