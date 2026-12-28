import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedLong
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.UnitaryTempered
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberHalfSums
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberStabilizer
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedBoundary
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.IntrinsicImage

/-! # The long operator for arbitrary irreducible tempered inducing modules -/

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
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set (ℂ ⊗[ℝ] l₀)} {ρM : X}
  (ν : LieCharacter ℂ (ℂ ⊗[ℝ] l₀))

set_option quotPrecheck false
local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "O" => (induction B.r ν τ d P e.i B.j)

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}

set_option maxHeartbeats 12500000 in
/-- The long image theorem in the two normalized algebraic inductions, with one
ordinary temperedness condition on the irreducible unitary inducing module.

Blueprint: unitary_shimura.algebraic_langlands_quotient
-/
theorem algebraic_langlands_quotient
    (ho : Opposite A B a)
    (hs : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (C : CartanChamber.{w₀} b J A a i N)
    (F : CartanChamber.{w₁} b J B (-a) i' M)
    (hRe : ∀ y, (ν (C.H₀ (y,0))).re =
      (killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0)))).re)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hρ : IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM)
    (k : H) (D : Dual ℝ X → Dual ℝ X) (hD : Function.Surjective D)
    (π : _root_.Equiv.Perm J) (hr : ∀ y, D y ρM = y ρM)
    (hπ : ∀ y (i : J), D y (R.root (π i)) = y (R.root i))
    (hH : ∀ y, Q.adjoint k (C.H₀ (y,0)) = F.H₀ (D y,0))
    (he : Submodule.span ℂ (Q.adjoint k '' N) = Submodule.span ℂ M)
    {L : Type*} [Group L] {r : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q r τ d)
    (ht : HasTemperedExponents R J ρM (fun y ↦ d (C.H₀ (y,0))) (d '' N))
    {negRoots posRoots : Set g} {S : SplitCartan P b Z}
    (W : RestrictedIwasawa S negRoots posRoots) (hS : S.A F.x = -e.b a)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots) :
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
  obtain ⟨ξ,⟨hξ,hκ⟩,_⟩ := C.grading
  have hνR (y : Dual ℝ X) : (ν (C.H₀ (y,0))).re = y ξ := by
    rw [hRe,hκ,splitValue_real,Complex.ofReal_re]
  obtain ⟨hp,hn⟩ := ht.unitary_pair (Z := fun y ↦ C.H₀ (y,0))
    (Z' := fun y ↦ F.H₀ (y,0)) (M := M) hE hd hZ hN k D hD π hr hπ hH
    (fun Y hY ↦ by rw [← he]; exact Submodule.subset_span ⟨Y,hY,rfl⟩)
  have hρ' : IsNilradicalHalfSum M (fun y ↦ F.H₀ (y,0)) ρM :=
    hρ.transport Q k D hD hr hH he
  have hsub (x y z : ℂ) : x + y - (y + z) = x - z := by abel
  have h₁ (y : Dual ℝ X) :
      (-ν (C.H₀ (y,0)) + halfTrace A.r (A.t (C.H₀ (y,0))) - C.normalizedTrace.r (y,0)).re =
        -y ξ - y ρM := by
    rw [C.half_trace ho hρ,hsub,Complex.sub_re,Complex.neg_re,hνR,Complex.ofReal_re]
  have h₂ (y : Dual ℝ X) :
      (ν (F.H₀ (y,0)) + halfTrace B.r (B.t (F.H₀ (y,0))) - F.normalizedTrace.r (y,0)).re =
        -y ξ - y ρM := by
    rw [F.half_trace ho.symm hρ',hsub,hneg,map_neg,Complex.sub_re,Complex.neg_re,
      hνR,Complex.ofReal_re]
  obtain ⟨hI,hO,hh,hj,hm,hv,hT,hi₀⟩ := restricted_long ν hE.1.1 ho hs hν hν₀ hE.1.2.1
    C.normalizedTrace F.normalizedTrace hξ h₁ h₂ hp hn W hS hi hi'
  refine ⟨hI,hO,hh,hj,hm,hv,hT,fun T ht₀ ↦ ?_⟩
  obtain ⟨hk,hi₁,_⟩ := kernel_of_proper_vanishing hv T ht₀
  obtain ⟨hK,hR,hV,hY,hf,hu⟩ := hi₀ T ht₀
  refine ⟨hk,hi₁,hK,hR,hV,hY,hf,hu,?_⟩
  intro Z _ _ σ hσ q hq
  exact equiv_range_of_simple_quotient T hk q hq

end Langlands.RealCoveringGroups.StandardIntegral
