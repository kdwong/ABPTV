import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardLongOperator
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberHalfSumExists
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaOfInvolution

/-! # The Langlands quotient from a real form and an involution -/

noncomputable section

open scoped TensorProduct
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ w₁ v κ γ ε

variable {ι : Type} {X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  {b : R.Base} {J : Set ι} [Fintype J]
  {K : Type κ} {g : Type γ} {l₀ : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l₀] [LieAlgebra ℝ l₀] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H (ℂ ⊗[ℝ] l₀)} {e : PairEmbedding Q P}


variable {A : Splitting e p} {a : (ℂ ⊗[ℝ] l₀)} {i : u →ₗ⁅ℂ⁆ g} {N : Set (ℂ ⊗[ℝ] l₀)}
  {E : Type v} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  {τ : Representation ℂ H E} {d : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ End ℂ E}
  [HasCentralRadical ℂ (ℂ ⊗[ℝ] l₀)] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  [(joint τ d).IsIrreducible]

attribute [local instance] PairInduction.additive CompactInduction.additive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  [Module.Finite ℂ u'] [LieModule.IsNilpotent u' u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set (ℂ ⊗[ℝ] l₀)}
  (ν : LieCharacter ℂ (ℂ ⊗[ℝ] l₀))

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}

set_option maxHeartbeats 9500000 in
/-- A single ordinary exponent criterion and real Cartan hypotheses suffice.
The half sum, restricted data and nonzero long operator are all obtained here.

Blueprint: unitary_shimura.long_from_involution
-/
theorem long_from_involution
    (ho : Opposite A B a)
    (hs : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (C : CartanChamber.{w₀} b J A a i N)
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hRe : ∀ y, (ν (C.H₀ (y,0))).re =
      (killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0)))).re)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    {L : Type*} [Group L] {r : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q r τ d)
    (ht : ∀ ρM, IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM →
      HasTemperedExponents R J ρM (fun y ↦ d (C.H₀ (y,0))) (d '' N))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (hf : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i', V ≠ 0 → ∀ z : ℂ, ⁅e.b (F.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (m : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (hθ : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (had : ∀ x k, σ (P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0)))) =
      P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0))))
    (hk : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) :
    harishChandra P I ∧ harishChandra P O ∧
    harishChandra P (I).head ∧ harishChandra P (GK.submodule (X := O) (O).socle) ∧
    IsMonoform (O).obj.ρ ∧
    (∀ U : Subrepresentation (I).obj.ρ, U ≠ ⊤ →
      ∀ f : IntertwiningMap U.toRepresentation (O).obj.ρ, f = 0) ∧
    (∃ T : IntertwiningMap (I).obj.ρ (O).obj.ρ, T ≠ 0) ∧
    ∀ T : IntertwiningMap (I).obj.ρ (O).obj.ρ, T ≠ 0 →
      IsGreatest {U : Subrepresentation (I).obj.ρ | U ≠ ⊤} (T.ker _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      T.ker _ _ = (I).radical ∧ T.range _ _ = (O).socle ∧
      (I).head.obj.ρ.IsIrreducible ∧ (O).socle.toRepresentation.IsIrreducible ∧
      (∃! α : Representation.Equiv (I).head.obj.ρ (O).socle.toRepresentation,
        ∀ v, (α ((GK.projection (X := I) (I).radical).hom.hom v)).val = T v) ∧
      (∀ f : IntertwiningMap (I).obj.ρ (O).obj.ρ, ∃! c : ℂ, f = c • T) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (σ : Representation ℂ (FreeMonoid (K ⊕ g)) Z), σ.IsIrreducible →
        ∀ q : IntertwiningMap (I).obj.ρ σ, Function.Surjective q →
          ∃! α : Representation.Equiv σ (T.range _ _).toRepresentation,
            ∀ v, (α (q v)).val = T v := by
  obtain ⟨_,_,S,_,_,_,_,hA,_,h₁,h₂,⟨W⟩⟩ :=
    C.restricted_iwasawa_of_involution F hneg hc hf m hz θ hi hK hθ hσ hb had hk
  obtain ⟨ρM,hρ,_⟩ := C.exists_unique_half_sum ho W hA h₁
  exact standard_long_operator ν ho hs hν hν₀ C F hRe hneg hρ hd hZ hN hE
    (ht ρM hρ) W hA h₁ h₂

end Langlands.RealCoveringGroups.StandardIntegral
