import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.SpecializeInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Families.ExceptionalValues
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularSpecialization

/-! # Generic morphisms suffice for a nonzero specialization -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g V E : Type*} [Group K] [Group H]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {G : ComplexAffineGroup H} {τ : Representation ℂ H E}

set_option maxHeartbeats 1650000 in
/-- Pointwise existence of a morphism on the simple parameters is
sufficient. No prescribed common matrix coefficient is required.

Blueprint: harish_chandra.generic_specialization
-/
theorem generic_specialization
    (i : H →* K) (hi : ∀ f, P.group.Regular f → G.Regular (f ∘ i))
    (hG : G.IsReductive) (ha : G.FiniteMultiplicities τ)
    (q : V →ₗ[ℂ] E) (hk : ∀ k v, q (ρ (i k) v) = τ k (q v))
    (hsep : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (ν : ℂ → LieCharacter ℂ l) (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)
    (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)
    (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l) (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
    (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V) (hσ : ∀ z, IsGKModule P ρ (σ z))
    (hq : ∀ z Y v, q (σ z (j Y) v) = action r (ν z) d Y (q v))
    (j' : p' →ₗ⁅ℂ⁆ g) (r' : p' →ₗ⁅ℂ⁆ l) (hs' : ∀ X, ∃ Y Z, X = j' Y + P.embedding Z)
    (δ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V) (hδ : ∀ z, IsGKModule P ρ (δ z))
    (hq' : ∀ z Y v, q (δ z (j' Y) v) = action r' (ν z) d Y (q v))
    (S : Set ℂ) (hS : S.Infinite) (x : ℂ) (hx : x ∉ S)
    (hgen : IsFinitelyGeneratedLieAction (σ x))
    (hsim : ∀ z ∈ S, (joint ρ (σ z)).IsIrreducible)
    (hex : ∀ z ∈ S, ∃ T : Hom ρ (σ z) ρ (δ z), T ≠ 0) :
    let R := Algebra.adjoin ℂ (Set.range (fun a : Module.Dual ℂ ℂ ↦ (a : ℂ → ℂ)))
    ∃ T : Hom ρ (σ x) ρ (δ x), T ≠ 0 ∧ IsRegularSpecialization R S x σ δ T := by
  classical
  have hall (z : ℂ) : ∃ T : Hom ρ (σ z) ρ (δ z), z ∈ S → T ≠ 0 := by
    by_cases h : z ∈ S
    · obtain ⟨T,ht⟩ := hex z h
      exact ⟨T,fun _ ↦ ht⟩
    · exact ⟨0,fun hz ↦ (h hz).elim⟩
  choose T ht using hall
  let A := fun z ↦ Hom.group (T z)
  have hA (z : ℂ) (X : g) (v : V) : A z (σ z X v) = δ z X (A z v) := Hom.lie _ _ _
  obtain ⟨z₀,h₀⟩ := hS.nonempty
  have := hsim z₀ h₀
  obtain ⟨u,f,hf⟩ : ∃ u, ∃ f : Module.Dual ℂ V, f (A z₀ u) ≠ 0 := by
    by_contra! h
    exact ht z₀ h₀ (DFunLike.ext _ _ fun v ↦
      (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (h v))
  have hne (z) (hz : z ∈ S) : A z u ≠ 0 := by
    have := hsim z hz
    have hin := (IsIrreducible.injective_or_eq_zero (T z)).resolve_right (ht z hz)
    intro h
    have hu : u = 0 := hin (h.trans (map_zero _).symm)
    exact hf (by rw [hu,map_zero,map_zero])
  let c := fun z ↦ f (A z u)
  let D := {z ∈ S | c z = 0}
  have hD : D.Finite := by
    have hadm := admissible_of_evaluation (L := P.group) i hi hG ha q hk hsep
    obtain ⟨U,hU,hu⟩ := finite_images P.reductive hadm (hσ z₀).1 u
    exact finite_zero_coefficient (z₀ := z₀) (fun z ↦ A z u) ⟨U,hU,fun z ↦ hu (A z)⟩ hne c
      (rational_induction i hi hG ha q hk hsep ν hν d j r hs σ hσ hq j' r' hs' δ hδ hq'
        S z₀ h₀ A (fun z _ ↦ hA z) u f hf u)
  have h₁ : z₀ ∈ S \ D := ⟨h₀,fun hd ↦ hf hd.2⟩
  obtain ⟨b,m,B,_,hn,hb⟩ := specialize_induction i hi hG ha q hk hsep ν hν d j r hs σ hσ hq
    j' r' hs' δ hδ hq' (S \ D) z₀ h₁ A (fun z _ ↦ hA z)
    u f (fun _ hz he ↦ hz.2 ⟨hz.1,he⟩) (hS.sdiff hD) x hgen
  let s := fun z ↦ b.eval z / (c z * (z-x)^m)
  refine ⟨B,hn,fun z ↦ s z • A z,fun z _ X v ↦ ?_,fun v l ↦ ?_⟩
  · change s z • A z (σ z X v) = δ z X (s z • A z v)
    rw [map_smul,hA]
  · apply HasRegularValue.of_finite_exception (E := D) _ hD (fun h ↦ hx h.1)
    have hh := hb v l
    have he : (S \ D) \ {x} = S \ D := by
      ext z
      exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,fun hx' ↦ hx ((show z = x from hx') ▸ h.1)⟩⟩
    rw [he] at hh
    refine hh.congr fun z _ ↦ ?_
    change s z * l (A z v) = l (s z • A z v)
    rw [map_smul,smul_eq_mul]

end Langlands.HarishChandra.Parabolic
