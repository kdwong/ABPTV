import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TemperedStandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.InducedWeylProduct

import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HeadRange
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.IntrinsicImage

/-! # Weyl products of normalized standard operators and the simple long image -/

noncomputable section

open scoped Classical
open TensorProduct Module
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l₀ u u' : Type*}
  [LieRing u'] [LieAlgebra ℂ u'] [Module.Finite ℂ u'] [LieModule.IsNilpotent u' u'] [Group H] [Group K]
  [LieRing l₀] [LieAlgebra ℝ l₀] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H (ℂ ⊗[ℝ] l₀)} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ (ℂ ⊗[ℝ] l₀)] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E} {d : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  {a : (ℂ ⊗[ℝ] l₀)}

variable {ι₀ : Type} {X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ ρM : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (ν : LieCharacter ℂ (ℂ ⊗[ℝ] l₀))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


universe u₀ w₀ w₁

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}
variable {i : u →ₗ⁅ℂ⁆ g} {i' : u' →ₗ⁅ℂ⁆ g} {N M : Set (ℂ ⊗[ℝ] l₀)}


set_option maxHeartbeats 13800000 in
/-- For normalized algebraic inductions from one tempered Levi module, coherent
operators compose along every admissible length-additive Weyl product.
The long value identifies the simple head and the opposite socle.

Blueprint: unitary_shimura.algebraic_weyl_factorization
-/
theorem algebraic_weyl_factorization
    (ho : Opposite (A s) (A t) a)
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (C : CartanChamber.{w₀} b R (A s) a i N)
    (F : CartanChamber.{w₁} b R (A t) (-a) i' M)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hμ : ∀ y, killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0))) = (y ξ : ℂ))
    (hRe : ∀ y, (ν (C.H₀ (y,0))).re = y ξ)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hρ : IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM)
    {L : Type*} [Group L] {r : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q r τ d)
    (htemp : HasTemperedExponents P₀ R ρM (fun y ↦ d (C.H₀ (y,0))) (d '' N))
    {negRoots posRoots : Set g} {S : SplitCartan P b Z}
    (W : RestrictedIwasawa S negRoots posRoots) (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hk : ∀ k, ∃ l, S.compact.a l = e.i (r k))
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallLevi.{u₀} (A i) (A k) (splitExtension C.inducingDirection) (complexWall r.val))) :
    let U := fun i ↦ induction (A i).r ν τ d P e.i (A i).j
    ∃ T : ∀ i j, IntertwiningMap (U i).obj.ρ (U j).obj.ρ,
      (∀ i, harishChandra P (U i)) ∧ harishChandra P (U s).head ∧
      harishChandra P (GK.submodule (X := U t) (U t).socle) ∧
      (∀ i, T i i = IntertwiningMap.id _) ∧ (∀ i j : RelativeChamber P₀ R ξ,
        i.val ⊆ j.val → T i j ≠ 0) ∧
      (∀ i j r : RelativeChamber P₀ R ξ, i.val ⊆ j.val → j.val ⊆ r.val → T i r = (T j r).comp (T i j)) ∧
      (∀ (n : ℕ) (u : ℕ → {g : P₀.weylGroup // ∀ i ∈ R, P₀.weylGroupToPerm g i ∈ b.support})
          (v : ℕ → P₀.weylGroup),
        (u 0).val = 1 → (∀ i < n, (u (i+1)).val = v i * (u i).val) →
        (inversions P₀ b (u n).val).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
        let F := fun i ↦ weylChambers hξ (u i)
        T (F 0) (F n) = string T F n) ∧
      T s t ≠ 0 ∧
      (T s t).ker _ _ = (U s).radical ∧ (T s t).range _ _ = (U t).socle ∧
      ((T s t).range _ _).toRepresentation.IsIrreducible ∧
      (U s).head.obj.ρ.IsIrreducible ∧ (U t).socle.toRepresentation.IsIrreducible ∧
      (∃! α : Representation.Equiv (U s).head.obj.ρ (U t).socle.toRepresentation,
        ∀ v, (α ((GK.projection (X := U s) (U s).radical).hom.hom v)).val = T s t v) ∧
      (∀ F : IntertwiningMap (U s).obj.ρ (U t).obj.ρ, ∃! c : ℂ, F = c • T s t) ∧
      ∀ {Z' : Type*} [AddCommGroup Z'] [Module ℂ Z']
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z'), π.IsIrreducible →
        ∀ f : IntertwiningMap (U s).obj.ρ π, Function.Surjective f →
          ∃! α : Representation.Equiv π ((T s t).range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T s t v := by
  intro U
  obtain ⟨μ,hμ',_,σ,f,U₀,hU,_,hC,hfactors,hK,hR,hu⟩ :=
    tempered_standard_system s t A ν ho hstab hν hν₀ C F hξ hμ hRe hneg hρ
      hd hZ hN hE htemp W hA hk hi hi' hs ht hop hstage
  have hr₀ := induced_weyl_product A f hU s t hs hξ hK hR hu
  rw [hμ'] at hr₀
  obtain ⟨α,_,hT⟩ := hr₀
  have had (i) := GK.harish_chandra_equiv (U i) (hC i) (α i)
  exact ⟨fun i j ↦ transport (α i) (α j) 1 (U₀ i j),had,(U s).harish_chandra_head (had s),
    (U t).harish_chandra_submodule (had t) (U t).socle,hT⟩

end Langlands.RealCoveringGroups.StandardIntegral
