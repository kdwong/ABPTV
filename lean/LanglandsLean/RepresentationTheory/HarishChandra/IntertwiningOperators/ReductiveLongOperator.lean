import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardLongOperator
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CentralUnitaryRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralParabolicPart
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CentralInductionEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralMonoform
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransportVanishing

/-! # The long operator and a split central summand -/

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
  {τ : Representation ℂ H E}
  [HasCentralRadical ℂ (ℂ ⊗[ℝ] l₀)] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]

attribute [local instance] PairInduction.additive CompactInduction.additive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  [Module.Finite ℂ u'] [LieModule.IsNilpotent u' u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set (ℂ ⊗[ℝ] l₀)} {ρM : X}

variable {g₁ l₁ : Type*} [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing l₁] [LieAlgebra ℝ l₁]
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H (ℂ ⊗[ℝ] l₁)}
  {e₁ : PairEmbedding Q₁ P₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {m : (ℂ ⊗[ℝ] l₁) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] l₀)}
  {p₁ q₁ : Type*} [LieRing p₁] [LieAlgebra ℂ p₁] [LieRing q₁] [LieAlgebra ℂ q₁]
  {A₁ : Splitting e₁ p₁} {B₁ : Splitting e₁ q₁}
  {u₁ : g →ₗ⁅ℂ⁆ g₁} {n : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] l₁)}
  {d₁ : (ℂ ⊗[ℝ] l₁) →ₗ⁅ℂ⁆ Module.End ℂ E} [(joint τ d₁).IsIrreducible]

  (ν₁ : LieCharacter ℂ (ℂ ⊗[ℝ] l₁))

set_option quotPrecheck false
local notation "I" => (induction A₁.r ν₁ τ d₁ P₁ e₁.i A₁.j)
local notation "O" => (induction B₁.r ν₁ τ d₁ P₁ e₁.i B₁.j)

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}

set_option maxHeartbeats 15800000 in
/-- The long image and the universal quotient for arbitrary split central
characters, using only the two opposite parabolics.

Blueprint: unitary_shimura.reductive_long_operator
-/
theorem reductive_long_operator
    (hr : IsCentralSplitting P₁ P r u₁) (hm₀ : IsCentralSplitting Q₁ Q m n) (hι : e₁.i = e.i)
    (hj : ∀ Y, e₁.b (n Y) = u₁ (e.b Y)) (hj' : ∀ X, r (e₁.b X) = e.b (m X))
    (hp : ParabolicProjection r m A₁ A) (hq : ParabolicProjection r m B₁ B)
    (hn : ∀ X : l₀, ∃ Y : l₁, n ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (hν₁ : ∀ h Z, ν₁ (Q₁.adjoint h Z) = ν₁ Z) (hν₁₀ : ∀ U, ν₁ (Q₁.embedding U) = 0)
    (ho : Opposite A B a)
    (hs : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (C : CartanChamber.{w₀} b J A a i N)
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hRe : ∀ y, (ν₁ (n (C.H₀ (y,0)))).re =
      (killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0)))).re)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hρ : IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM)
    {L : Type*} [Group L] {r₀ : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r₀ k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q₁ r₀ τ d₁)
    (ht : HasTemperedExponents R J ρM (fun y ↦ d₁ (n (C.H₀ (y,0)))) ((d₁.comp n) '' N))
    {negRoots posRoots : Set g} {S : SplitCartan P b Z}
    (W : RestrictedIwasawa S negRoots posRoots) (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots) :
    harishChandra P₁ I ∧ harishChandra P₁ O ∧
    harishChandra P₁ (I).head ∧ harishChandra P₁ (GK.submodule (X := O) (O).socle) ∧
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
        (σ : Representation ℂ (FreeMonoid (K ⊕ g₁)) Z), σ.IsIrreducible →
        ∀ q : IntertwiningMap (I).obj.ρ σ, Function.Surjective q →
          ∃! α : Representation.Equiv σ (T.range _ _).toRepresentation,
            ∀ v, (α (q v)).val = T v := by
  obtain ⟨hir,hE₀,χ,hχs,eq⟩ := central_unitary_restriction hm₀ hn hE
  obtain ⟨hν,hν₀⟩ := hm₀.restrict_character ν₁ hν₁ hν₁₀
  obtain ⟨hI,hO,_,_,hm,hv,hT,hL⟩ :=
    standard_long_operator (ν₁.comp n) ho hs hν hν₀ C F hRe hneg hρ
      hd hZ hN hE₀ ht W hA hi hi'
  have _ := fun T hT ↦ @(hL T hT).2.2.2.2.2.2.2.2 E _ _
  obtain ⟨t,ht₀⟩ := e₁.b.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr e₁.faithful)
  have ht' (Y) : t (e₁.b Y) = Y := LinearMap.congr_fun ht₀ Y
  obtain ⟨c,hc,hc₀,hc'⟩ := hr.character ((χ.toLinearMap + ν₁.toLinearMap).comp t)
  have hc₁ (Y) : (χ.toLinearMap + ν₁.toLinearMap).comp t (e₁.b (centralPart m n Y)) =
      χ Y + ν₁ Y - ν₁ (n (m Y)) := by
    rw [LinearMap.comp_apply,ht']
    change χ (Y - n (m Y)) + ν₁ (Y - n (m Y)) = _
    rw [map_sub,hχs,sub_zero,map_sub,add_sub_assoc]
  have hp' (Y) : c (A₁.j Y) = χ (A₁.r Y) + ν₁ (A₁.r Y) - ν₁ (n (m (A₁.r Y))) := by
    rw [hc',hp.central_part hr hj hj' ho,hc₁]
  have hq' (Y) : c (B₁.j Y) = χ (B₁.r Y) + ν₁ (B₁.r Y) - ν₁ (n (m (B₁.r Y))) := by
    rw [hc',hq.central_part hr hj hj' ho.symm,hc₁]
  obtain ⟨h₁,α,_⟩ := hp.induction_equiv (ν := ν₁.comp n) (ν₁ := ν₁)
    hr.toIsPairProjection hι hE₀.1.1 hν hν₀ χ eq c hc hc₀ hp' hI
  obtain ⟨h₂,β,_⟩ := hq.induction_equiv (ν := ν₁.comp n) (ν₁ := ν₁)
    hr.toIsPairProjection hι hE₀.1.1 hν hν₀ χ eq c hc hc₀ hq' hO
  rw [← GK.joint_eq] at hm
  rw [← GK.joint_eq,← GK.joint_eq] at hv hT
  have hm₁ := (central_monoform hr.onto c hm).of_equiv β.symm
  have hv₁ := transport_vanishing α β (central_vanishing hr.onto c hv)
  obtain ⟨T₀,ht₀'⟩ := hT
  have ht₁ : centralHom r c T₀ ≠ 0 := fun e ↦
    ht₀' (DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun e v)
  refine ⟨h₁,h₂,(I).harish_chandra_head h₁,(O).harish_chandra_submodule h₂ _,hm₁,hv₁,
    ⟨_,transport_nonzero α β one_ne_zero ht₁⟩,fun T ht₀' ↦ ?_⟩
  obtain ⟨hK,hJ,_⟩ := kernel_of_proper_vanishing hv₁ T ht₀'
  obtain ⟨hk,hi₀,hs₀,hs₁,hα,hu⟩ := (I).intrinsic_image O h₂ hm₁ hv₁ T ht₀'
  refine ⟨hK,hJ,hk,hi₀,hs₀,hs₁,hα,hu,?_⟩
  intro Z _ _ σ hσ q hq
  exact equiv_range_of_simple_quotient T hK q hq

end Langlands.RealCoveringGroups.StandardIntegral
