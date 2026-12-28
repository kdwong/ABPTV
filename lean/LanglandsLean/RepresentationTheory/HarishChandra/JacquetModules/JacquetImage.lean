import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LeadingImage
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetForm

/-! # The algebraic image theorem from the exponent estimate and Casselman duality -/

noncomputable section

open Langlands.RealCoveringGroups Representation LieAlgebra

namespace Langlands.HarishChandra.Parabolic

open PairInduction Jacquet
attribute [local instance] PairInduction.additive
attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsGKModule P ρ σ)
  (i : H →* K) (j : p →ₗ⁅ℂ⁆ g)
  (r : p →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p) (ν : LieCharacter ℂ l)
  (τ : Representation ℂ H E) (d : l →ₗ⁅ℂ⁆ Module.End ℂ E)
  [(joint τ d).IsIrreducible]

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "D" => action r ν d
local notation "M" => (joint τ (action r ν d))
local notation "X" => (joint ρ σ)
local notation "J" => (inclusion i j)


set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The algebraic image argument. The two inputs from Jacquet theory
are the exponent estimate on ordinary coinvariants and the pairing.

Blueprint: harish_chandra.jacquet_image
-/
theorem jacquet_image {G : ComplexAffineGroup H}
    (hi : ∀ f, P.group.Regular f → G.Regular (f ∘ i))
    (hG : G.IsReductive) (hτ : G.IsRational τ) (had : G.FiniteMultiplicities τ)
    (ht : ∀ Z, r (t Z) = Z) (a : p)
    (hs : LinearMap.ker r.toLinearMap ≤ Submodule.span ℂ
      {Y : p | r Y = 0 ∧ ∃ c : ℝ, c < 0 ∧ ⁅a, Y⁆ = (c : ℂ) • Y})
    (hfix : ∀ k, P.adjoint (i k) (j a) = j a) (hc : ∀ Z, ⁅j a,j (t Z)⁆ = 0)
    {R : Set g} (hR : ∀ Y ∈ R, ∃ c : ℝ, 0 < c ∧ ⁅j a,Y⁆ = (c : ℂ) • Y)
    (hrk : ∀ k Y, Y ∈ R → P.adjoint (i k) Y ∈ R)
    (hrl : ∀ Z Y, Y ∈ R → ⁅j (t Z),Y⁆ ∈ R)
    (e : F →ₗ[ℂ] Module.Dual ℂ E)
    (hk : ∀ k f x, e (dual ρ (i k)⁻¹ f) x = e f (τ k x))
    (hd : ∀ Z f x, e (-(dualLie h (j (t Z)) f)) x = e f (D (t Z) x))
    (he : ∀ f : F, (∀ w, e ((joint (dual ρ) (dualLie h)) w f) = 0) → f = 0)
    (he₀ : ∃ f, e f ≠ 0)
    {χ : ℂ} (hχ : ∀ f, e (dualLie h (j a) f) = χ • e f)
    (h₁ : power (dualLie h '' R) 1 ≤ LinearMap.ker e)
    (hb : ∃ b : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → b.eval (χ - t) ≠ 0) ∧
      ∀ f, e f = 0 → Polynomial.aeval (dualLie h (j a)) b f ∈ power (dualLie h '' R) 1)
    {ha : ∀ n, power (dualLie h '' R) n ≤ (power (dualLie h '' R) n).comap (dualLie h (j a))}
    (B : V →ₗ[ℂ] Module.Dual ℂ (weightSpace ha χ))
    (hB : IsLeadingPairing h i B) :
    ∃ T : IntertwiningMap X (space P J M).toRepresentation,
      IsGreatest {S : Subrepresentation X | S ≠ ⊤} (T.ker _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ C : Subrepresentation X, C ≠ ⊤ →
        ∀ b : C.toRepresentation.IntertwiningMap (T.range _ _).toRepresentation, b = 0) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ q : IntertwiningMap X π, Function.Surjective q →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (q v)).val = T v := by

  obtain ⟨b,hb,hb'⟩ := hb
  obtain ⟨L,hn,hz,hK,hL,hN,hl⟩ :=
    Jacquet.leading_form h i hR ha hfix hrk e hχ h₁ b hb hb' he₀ B hB
  have hw := leading_represented h i τ hi hG hτ had e hk L hK hz
  have hβ := leading_functional h i j r t ν τ d ht a hs e hk hd L hK
    (fun Z ↦ hL _ (hc Z) (hrl Z))
    (fun Y _ c hc he ↦ hN (j Y) c hc (by rw [← j.map_lie, he, map_smul])) hw hn
  obtain ⟨T,_,_,hT⟩ := leading_image h i j r t ν τ d ht e he L hn hl hβ
  exact ⟨T,hT⟩

end Langlands.HarishChandra.Parabolic
