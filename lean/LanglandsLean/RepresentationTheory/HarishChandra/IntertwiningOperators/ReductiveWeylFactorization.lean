import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CentralUnitaryRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CentralParabolicSystem
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TemperedStandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.InducedWeylProduct

import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HeadRange
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.IntrinsicImage

/-! # Weyl products with an arbitrary split central character -/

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
  {τ : Representation ℂ H E}
  {a : (ℂ ⊗[ℝ] l₀)}

variable {ι₀ : Type} {X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ ρM : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


universe u₀ w₀ w₁

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}
variable {i : u →ₗ⁅ℂ⁆ g} {i' : u' →ₗ⁅ℂ⁆ g} {N M : Set (ℂ ⊗[ℝ] l₀)}


variable {g₁ l₁ : Type*} [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing l₁] [LieAlgebra ℝ l₁]
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H (ℂ ⊗[ℝ] l₁)}
  {e₁ : PairEmbedding Q₁ P₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {m : (ℂ ⊗[ℝ] l₁) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] l₀)}
  {p₁ : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p₁ i)] [∀ i, LieAlgebra ℂ (p₁ i)]
  {u₁ : g →ₗ⁅ℂ⁆ g₁} {n : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] l₁)}
  {d₁ : (ℂ ⊗[ℝ] l₁) →ₗ⁅ℂ⁆ Module.End ℂ E} [(joint τ d₁).IsIrreducible]

set_option maxHeartbeats 15500000 in
/-- Simultaneous normalization, length-additive products and the universal simple
quotient for any irreducible tempered module of the enlarged Levi.

Blueprint: unitary_shimura.reductive_weyl_factorization
-/
theorem reductive_weyl_factorization
    (B₁ : ∀ i, Splitting e₁ (p₁ i)) (ν₁ : LieCharacter ℂ (ℂ ⊗[ℝ] l₁))
    (hr : IsCentralSplitting P₁ P r u₁) (hm₀ : IsCentralSplitting Q₁ Q m n) (hι : e₁.i = e.i)
    (hj : ∀ Y, e₁.b (n Y) = u₁ (e.b Y)) (hj' : ∀ X, r (e₁.b X) = e.b (m X))
    (hpp : ∀ i, ParabolicProjection r m (B₁ i) (A i))
    (hn : ∀ X : l₀, ∃ Y : l₁, n ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (hν₁ : ∀ h Z, ν₁ (Q₁.adjoint h Z) = ν₁ Z) (hν₁₀ : ∀ U, ν₁ (Q₁.embedding U) = 0)
    (ho : Opposite (A s) (A t) a)
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (C : CartanChamber.{w₀} b R (A s) a i N)
    (F : CartanChamber.{w₁} b R (A t) (-a) i' M)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hμ : ∀ y, killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0))) = (y ξ : ℂ))
    (hRe : ∀ y, (ν₁ (n (C.H₀ (y,0)))).re = y ξ)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hρ : IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM)
    {L : Type*} [Group L] {r₀ : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r₀ k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q₁ r₀ τ d₁)
    (htemp : HasTemperedExponents P₀ R ρM (fun y ↦ d₁ (n (C.H₀ (y,0)))) ((d₁.comp n) '' N))
    {negRoots posRoots : Set g} {S : SplitCartan P b Z}
    (W : RestrictedIwasawa S negRoots posRoots) (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hk : ∀ k, ∃ l, S.compact.a l = e.i (r₀ k))
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallLevi.{u₀} (A i) (A k) (splitExtension C.inducingDirection) (complexWall r.val))) :
    let U := fun i ↦ induction (B₁ i).r ν₁ τ d₁ P₁ e₁.i (B₁ i).j
    ∃ T : ∀ i j, IntertwiningMap (U i).obj.ρ (U j).obj.ρ,
      (∀ i, harishChandra P₁ (U i)) ∧ harishChandra P₁ (U s).head ∧
      harishChandra P₁ (GK.submodule (X := U t) (U t).socle) ∧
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
        (π : Representation ℂ (FreeMonoid (K ⊕ g₁)) Z'), π.IsIrreducible →
        ∀ f : IntertwiningMap (U s).obj.ρ π, Function.Surjective f →
          ∃! α : Representation.Equiv π ((T s t).range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T s t v := by
  intro U
  obtain ⟨hir,hE₀,χ,hχs,eq⟩ := central_unitary_restriction hm₀ hn hE
  obtain ⟨hν,hν₀⟩ := hm₀.restrict_character ν₁ hν₁ hν₁₀
  obtain ⟨μ,hμ',_,σ,f,U₀,hU,_,hC,_,hK,hR,hu⟩ :=
    tempered_standard_system s t A (ν₁.comp n) ho hstab hν hν₀ C F hξ hμ hRe hneg hρ
      hd hZ hN hE₀ htemp W hA hk hi hi' hs ht hop hstage
  obtain ⟨η,hη,_,π,q,hf,D,_,_,hD,hC₁,hK₁,hR₁,hu₁⟩ :=
    central_parabolic_system hr hι hj hj' hpp hop χ hχs eq ν₁ hμ' f hU hC s t hK hR hu
  have hr₀ := induced_weyl_product B₁ hf hD s t hs hξ hK₁ hR₁ hu₁
  rw [hη] at hr₀
  obtain ⟨α,_,hT⟩ := hr₀
  have had (i) := GK.harish_chandra_equiv (U i) (hC₁ i) (α i)
  exact ⟨fun i j ↦ transport (α i) (α j) 1 (D i j),had,(U s).harish_chandra_head (had s),
    (U t).harish_chandra_submodule (had t) (U t).socle,hT⟩

end Langlands.RealCoveringGroups.StandardIntegral
