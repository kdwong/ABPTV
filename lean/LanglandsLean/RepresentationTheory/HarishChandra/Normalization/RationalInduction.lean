import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SimpleParameter
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RationalIntertwiner
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRestriction

/-! # Rational normalization of parabolic intertwining operators -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Representation

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p' l g V E Ω : Type*} [Group K] [Group H]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p'] [LieAlgebra ℂ p']
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup Ω] [Module ℂ Ω] [Module.Finite ℂ Ω]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {G : ComplexAffineGroup H} {τ : Representation ℂ H E}

set_option maxHeartbeats 800000 in
/-- Any coefficient nonzero at one simple parameter can be used to
normalize an intertwining integral rationally on the compact space.

Blueprint: harish_chandra.rational_induction
-/
theorem rational_induction
    (i : H →* K) (hi : ∀ f, P.group.Regular f → G.Regular (f ∘ i))
    (hG : G.IsReductive) (ha : G.FiniteMultiplicities τ)
    (q : V →ₗ[ℂ] E) (hk : ∀ k v, q (ρ (i k) v) = τ k (q v))
    (hsep : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
    (ν : Ω → LieCharacter ℂ l) (hν : ∀ Y, ∃ a : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = a z)
    (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)
    (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l) (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
    (σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V) (hσ : ∀ z, IsGKModule P ρ (σ z))
    (hq : ∀ z Y v, q (σ z (j Y) v) = action r (ν z) d Y (q v))
    (j' : p' →ₗ⁅ℂ⁆ g) (r' : p' →ₗ⁅ℂ⁆ l) (hs' : ∀ X, ∃ Y Z, X = j' Y + P.embedding Z)
    (δ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V) (hδ : ∀ z, IsGKModule P ρ (δ z))
    (hq' : ∀ z Y v, q (δ z (j' Y) v) = action r' (ν z) d Y (q v))
    (S : Set Ω) (z₀ : Ω) (hz : z₀ ∈ S) [(joint ρ (σ z₀)).IsIrreducible]
    (A : Ω → ρ.IntertwiningMap ρ) (hA : ∀ z ∈ S, ∀ X v, A z (σ z X v) = δ z X (A z v))
    (u : V) (f : Module.Dual ℂ V) (hf : f (A z₀ u) ≠ 0) (v : V) (b : Module.Dual ℂ V) :
    let R := Algebra.adjoin ℂ (Set.range (fun a : Module.Dual ℂ Ω ↦ (a : Ω → ℂ)))
    ∃ p ∈ R, ∃ t ∈ R, p z₀ ≠ 0 ∧ ∀ z ∈ S, p z * b (A z v) = t z * f (A z u) := by
  let T := fun z (h : z ∈ S) ↦ mkHom (ρ := ρ) (τ := ρ) (σ := σ z) (δ := δ z)
    (A z).toLinearMap ((A z).isIntertwining _ _) (hA z h)
  have hT : T z₀ hz ≠ 0 := by
    intro h
    have he : A z₀ u = 0 := DFunLike.congr_fun h u
    exact hf (by rw [he, map_zero])
  have hadm := admissible_of_evaluation (L := P.group) i hi hG ha q hk hsep
  have hbij : Function.Bijective (A z₀) :=
    bijective_at_simple P.reductive (hσ z₀).1 hadm (T z₀ hz) hT
  let e := (A z₀).ofBijective hbij
  let R := Algebra.adjoin ℂ (Set.range (fun a : Module.Dual ℂ Ω ↦ (a : Ω → ℂ)))
  exact rational_intertwiner P.reductive (hσ z₀).1 hadm R S z₀
    (fun z ↦ joint ρ (σ z)) (fun z ↦ joint ρ (δ z))
    (polynomial_action j r ν d σ hσ hs q hsep hq hν)
    (polynomial_action j' r' ν d δ hδ hs' q hsep hq' hν)
    e ((T z₀ hz).isIntertwining _ _) A (fun z h ↦ (T z h).isIntertwining _ _) u f hf v b

end Langlands.HarishChandra.Parabolic
