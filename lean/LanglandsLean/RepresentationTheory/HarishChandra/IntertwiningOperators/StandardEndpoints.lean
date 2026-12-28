import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeEndpoints
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransferLine
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.RadicalExtremal

/-! # The line of morphisms in any given realizations of the end modules -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
  {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {g : Type*} [LieRing g] [LieAlgebra ℂ g] {I : Type*} {C : I → Finset ι} {x w : Ω}
  {π : I → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  {P : HarishChandraPair K g}

set_option maxHeartbeats 1800000 in
/-- Transfer of the extremal submodules and simultaneous prescription of the long map.

Blueprint: harish_chandra.standard_endpoints
-/
theorem IsStandardSystem.end_modules (h : IsStandardSystem ρ π C w x D)
    (s t : I) (hs : ∀ i, C s ⊆ C i)
    (hker : IsGreatest {V : Subrepresentation (joint ρ (π s x)) | V ≠ ⊤} ((D s t).ker _ _))
    (him : IsLeast {V : Subrepresentation (joint ρ (π t x)) | V ≠ ⊥} ((D s t).range _ _))
    (hu : ∀ B : Hom ρ (π s x) ρ (π t x), ∃! c : ℂ, B = c • D s t)
    (M N : GK P) (α : (joint ρ (π s x)).Equiv M.obj.ρ) (β : (joint ρ (π t x)).Equiv N.obj.ρ) :
    (∃ T : IntertwiningMap M.obj.ρ N.obj.ρ, T ≠ 0) ∧
    ∀ T : IntertwiningMap M.obj.ρ N.obj.ρ, T ≠ 0 →
      IsGreatest {V : Subrepresentation M.obj.ρ | V ≠ ⊤} (T.ker _ _) ∧
      IsLeast {V : Subrepresentation N.obj.ρ | V ≠ ⊥} (T.range _ _) ∧
      T.ker _ _ = M.radical ∧ T.range _ _ = N.socle ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ V : IntertwiningMap M.obj.ρ N.obj.ρ, ∃! c : ℂ, V = c • T) ∧
      ((s = t → ∀ v, T (α v) = β v) →
        ∃ F : ∀ i j, Hom ρ (π i x) ρ (π j x), IsStandardSystem ρ π C w x F ∧
          transport α β 1 (F s t) = T) := by
  refine ⟨⟨transport α β 1 (D s t),?_⟩,fun T hT ↦ ?_⟩
  · intro he
    apply (h.regular s t (hs t)).1
    refine DFunLike.ext _ _ fun v ↦ β.injective ?_
    have hh := DFunLike.congr_fun he (α v)
    rw [transport_apply,Representation.Equiv.symm_apply_apply,one_smul] at hh
    exact hh.trans (map_zero β).symm
  obtain ⟨h₃,h₄,h₅,h₆⟩ := transfer_line α β (D s t) hker him hu T hT
  exact ⟨h₃,h₄,(M.radical_eq _ h₃).symm,(N.socle_eq _ h₄).symm,h₅,h₆,
    h.prescribe_endpoints s t hs hu α β T hT⟩

end Langlands.HarishChandra
