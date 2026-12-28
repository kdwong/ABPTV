import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteSeparatingSpace
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactEnlargement
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactGenerators
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation

/-! # Finite generation by detection in the restricted dual -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}

variable {g D : Type*} [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  [AddCommGroup D] [Module ℂ D] {π : Representation ℂ (FreeMonoid (K ⊕ g)) D}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- If a finite-dimensional space meets each nonzero submodule of the
contragredient, then the original module is finitely generated.

Blueprint: harish_chandra.generating_dual
-/
theorem generated_of_dual (h : IsGKModule P ρ σ)
    (e : Representation.Equiv π (joint (dual ρ) (dualLie h))) (S : Submodule ℂ D)
    (hf : Module.Finite ℂ S)
    (hd : ∀ A : Subrepresentation π, A ≠ ⊥ → ∃ v ∈ A, v ∈ S ∧ v ≠ 0) :
    IsFinitelyGeneratedLieAction σ := by
  let F := (finitePart ρ.dual).toSubmodule
  let T := F.subtype.comp e.toLinearMap
  obtain ⟨L,hl,hq⟩ := finite_separating_space (S.map T)
  obtain ⟨U,hu,_,hfin⟩ := finite_enlargement h.1.1
    (S := ⊤) (fun _ ↦ by simp) (le_top (a := L)) hl
  refine finite_generation_of_compact h U hfin fun N hn ↦ top_unique fun x _ ↦ ?_
  by_contra hx
  obtain ⟨q,hqx,hqN⟩ := exists_dual_annihilator h N hx
  let A : Subrepresentation π :=
    ⟨N.toSubmodule.dualAnnihilator.comap T, fun a v hv ↦ by
      change T (π a v) ∈ N.toSubmodule.dualAnnihilator
      change (e (π a v)).val ∈ N.toSubmodule.dualAnnihilator
      rw [show e (π a v) = joint (dual ρ) (dualLie h) a (e v) from e.isIntertwining _ _ a v]
      exact (Submodule.mem_dualAnnihilator _).mpr
        (dual_annihilator_stable h N (e v) ((Submodule.mem_dualAnnihilator _).mp hv) a)⟩
  have ha : A ≠ ⊥ := by
    obtain ⟨y,hy⟩ := e.surjective q
    change e y = q at hy
    have hu : y ∈ A := by
      change (e y).val ∈ N.toSubmodule.dualAnnihilator
      rw [hy]
      exact (Submodule.mem_dualAnnihilator _).mpr hqN
    intro hA
    rw [hA] at hu
    apply hqx
    rw [← hy,show y = 0 from hu,map_zero]
    rfl
  obtain ⟨v,hv,hvS,hv₀⟩ := hd A ha
  have hz := hq (T v) ⟨v,hvS,rfl⟩ (fun w hw ↦
    (Submodule.mem_dualAnnihilator _).mp hv w (hn (hu hw)))
  exact hv₀ (e.injective ((show e v = 0 from Subtype.ext hz).trans (map_zero e).symm))

end Langlands.HarishChandra.Casimir
