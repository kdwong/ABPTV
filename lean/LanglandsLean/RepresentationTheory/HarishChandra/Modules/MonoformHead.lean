import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualQuotients
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.MaximalSubmodule
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient

/-! # The simple quotient of a module with monoform dual -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  {π : Representation ℂ (FreeMonoid (K ⊕ g)) W}

set_option quotPrecheck false
local notation "ρ₀" => (joint ρ σ)
local notation "D" => (joint (dual ρ) (dualLie h))

/-- For any simple quotient the kernel contains every proper submodule.
The quotient is absent as a subquotient of that kernel.

Blueprint: harish_chandra.monoform_head
-/
theorem greatest_of_dual_monoform (hm : IsMonoform D)
    [π.IsIrreducible] (q : IntertwiningMap ρ₀ π) (hq : Function.Surjective q) :
    IsGreatest {C : Subrepresentation ρ₀ | C ≠ ⊤} (q.ker _ _) ∧
    ∀ C : Subrepresentation ρ₀, C ≠ ⊤ →
      ∀ b : C.toRepresentation.IntertwiningMap π, b = 0 := by
  have hn : (q.ker _ _) ≠ ⊤ := by
    intro he
    apply (bot_ne_top : (⊥ : Subrepresentation π) ≠ ⊤)
    refine top_unique fun z _ ↦ ?_
    obtain ⟨v,rfl⟩ := hq z
    exact (show v ∈ q.ker _ _ from he.symm ▸ Submodule.mem_top)
  have hq' : q ≠ 0 := by
    intro he
    exact hn (top_unique fun v _ ↦ DFunLike.congr_fun he v)
  have hz (C : Subrepresentation ρ₀) (hc : C ≠ ⊤)
      (b : C.toRepresentation.IntertwiningMap π) : b = 0 :=
    (IsIrreducible.surjective_or_eq_zero b).resolve_left (no_common_quotient h hm q hq hq' C hc b)
  refine ⟨⟨hn,fun C hc v hv ↦ ?_⟩,hz⟩
  let a : C.toRepresentation.IntertwiningMap ρ₀ := ⟨C.toSubmodule.subtype,fun _ ↦ rfl⟩
  exact DFunLike.congr_fun (hz C hc (q.comp a)) ⟨v,hv⟩

set_option backward.isDefEq.respectTransparency false in
/-- Finite generation supplies the maximal submodule. Monoformness
of the finite dual makes this the greatest proper submodule.

Blueprint: harish_chandra.monoform_head
-/
theorem head_of_dual_monoform (hg : IsFinitelyGeneratedLieAction σ) (hm : IsMonoform D) :
    ∃ C : Subrepresentation ρ₀, IsGreatest {B | B ≠ ⊤} C ∧
      (GK.quotient (X := ofActions h) C).obj.ρ.IsIrreducible ∧
      ∀ B : Subrepresentation ρ₀, B ≠ ⊤ → ∀ b :
        B.toRepresentation.IntertwiningMap (GK.quotient (X := ofActions h) C).obj.ρ, b = 0 := by
  have := P.finite
  have : Nontrivial V := by
    rcases subsingleton_or_nontrivial V with hs|hs
    · have := hm.1
      obtain ⟨f,hf⟩ := exists_ne (0 : (finitePart ρ.dual).toSubmodule)
      exact (hf (Subtype.ext (LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0]; simp))).elim
    exact hs
  obtain ⟨C,hc⟩ := joint_coatom ρ hg
  let J := GK.quotient (X := ofActions h) C
  let q : IntertwiningMap ρ₀ J.obj.ρ := (GK.projection (X := ofActions h) C).hom.hom
  have hq : Function.Surjective q := C.toSubmodule.mkQ_surjective
  have he : q.ker _ _ = C := by
    ext v
    exact Submodule.Quotient.mk_eq_zero C.toSubmodule
  have hj := irreducible_of_coatom q hq (he.symm ▸ hc)
  obtain ⟨hk,hm'⟩ := greatest_of_dual_monoform h hm q hq
  exact ⟨C,he ▸ hk,hj,hm'⟩

end Langlands.HarishChandra
