import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.LineValue
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorValue

/-! # Realization on a punctured parameter line -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {x : ℂ}
  {T : Hom ρ (σ x) ρ (δ x)}

local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

/-- The family is defined at the chosen point and injective off
a countable exceptional set on the line.

Blueprint: harish_chandra.wall_family
-/
theorem IsLineSpecialization.wall_family_at (h : IsLineSpecialization x σ δ T)
    (hn : T ≠ 0) (hs : {z | ¬(joint ρ (σ z)).IsIrreducible}.Countable) :
    ∃ (D : Set ℂ) (A : ℂ → ρ.IntertwiningMap ρ), Dᶜ.Countable ∧ A x = Hom.group T ∧
      HasOperatorValue 𝓛 D x A (A x) ∧ A x ≠ 0 ∧
      (∀ t ∈ D, Function.Injective (A t)) ∧
      ∀ t ∈ insert x D, ∀ X v, A t (σ t X v) = δ t X (A t v) := by
  classical
  obtain ⟨S,hS,F,hF,hT⟩ := h
  obtain ⟨v,f,hf⟩ : ∃ v, ∃ f : Dual ℂ V, f (T v) ≠ 0 := by
    by_contra! hh
    exact hn (DFunLike.ext _ _ fun w ↦ (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (hh w))
  obtain ⟨_,_,q,hq,hp,he,hv⟩ := hT v f
  have hh : {z | q z = 0}.Finite := by
    by_contra hi
    exact mul_ne_zero hp hf (hv.trans (zero_on_infinite_line hi x q hq (fun _ h ↦ h)))
  let D := (insert x ((S ∪ {z | ¬(joint ρ (σ z)).IsIrreducible}) ∪ {z | q z = 0}))ᶜ
  let A := fun z ↦ if z = x then Hom.group T else F z
  have hx : A x = Hom.group T := if_pos rfl
  have h₀ (z) (hz : z ∈ D) : A z = F z ∧ z ∈ Sᶜ ∧ (joint ρ (σ z)).IsIrreducible ∧ q z ≠ 0 :=
    ⟨if_neg (fun he ↦ hz (.inl he)),fun he ↦ hz (.inr (.inl (.inl he))),
      Classical.byContradiction (fun h ↦ hz (.inr (.inl (.inr h)))),fun h ↦ hz (.inr (.inr h))⟩
  refine ⟨D,A,?_,hx,?_,?_,?_,?_⟩
  · simpa only [D,compl_compl] using ((hS.union hs).union hh.countable).insert x
  · rw [hx]
    intro u g
    obtain ⟨a,ha,b,hb,hm,ht,ht'⟩ := hT u g
    exact ⟨a,ha,b,hb,hm,fun z hz ↦ by
      change a z * g (A z u) = b z
      rw [(h₀ z hz).1]
      exact ht _ (h₀ z hz).2.1,ht'⟩
  · rw [hx]
    exact fun he ↦ hn (DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun he v)
  · intro z hz
    obtain ⟨heq,hz',hι,hq'⟩ := h₀ z hz
    let B : Hom ρ (σ z) ρ (δ z) :=
      mkHom (F z).toLinearMap ((F z).isIntertwining _ _) (hF _ hz')
    have hn' : B ≠ 0 := by
      intro ht
      apply hq'
      rw [← he _ hz']
      apply mul_eq_zero_of_right
      change f (F z v) = 0
      rw [show F z v = 0 from DFunLike.congr_fun ht v,map_zero]
    rw [heq]
    exact (IsIrreducible.injective_or_eq_zero B).resolve_right hn'
  · rintro z (rfl|hz) X u
    · rw [hx]; exact Hom.lie T X u
    · rw [(h₀ z hz).1]; exact hF _ (h₀ z hz).2.1 X u

/-- The punctured family without its prescribed value.

Blueprint: harish_chandra.wall_family
-/
theorem IsLineSpecialization.wall_family (h : IsLineSpecialization x σ δ T)
    (hn : T ≠ 0) (hs : {z | ¬(joint ρ (σ z)).IsIrreducible}.Countable) :
    ∃ (D : Set ℂ) (A : ℂ → ρ.IntertwiningMap ρ), Dᶜ.Countable ∧
      HasOperatorValue 𝓛 D x A (A x) ∧ A x ≠ 0 ∧
      (∀ t ∈ D, Function.Injective (A t)) ∧
      ∀ t ∈ insert x D, ∀ X v, A t (σ t X v) = δ t X (A t v) := by
  obtain ⟨D,A,hD,_,hA,h₀,hi,hl⟩ := h.wall_family_at hn hs
  exact ⟨D,A,hD,hA,h₀,hi,hl⟩

end Langlands.HarishChandra
