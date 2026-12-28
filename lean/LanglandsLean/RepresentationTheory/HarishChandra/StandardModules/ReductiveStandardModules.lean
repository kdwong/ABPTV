import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.FrameStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CentralImage
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.CentralCharacter

/-! # Langlands quotient and products after adjoining split central directions -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l u u' : Type*}
  [LieRing u'] [LieAlgebra ℂ u'] [Module.Finite ℂ u'] [LieModule.IsNilpotent u' u'] [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d).IsIrreducible]
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] [Module.Finite ℂ Ω]
  {ν : Ω → LieCharacter ℂ l} {a : l} {o w : Ω}

variable {ι₀ X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ ρM : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation

universe u₀ w₀ w₁ w₂

variable {i : u →ₗ⁅ℂ⁆ g} {i' : u' →ₗ⁅ℂ⁆ g} {N M : Set l}

variable {g₁ l₁ : Type*} [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing l₁] [LieAlgebra ℂ l₁]
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H l₁} {e₁ : PairEmbedding Q₁ P₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {m : l₁ →ₗ⁅ℂ⁆ l}
  {p₁ : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p₁ i)] [∀ i, LieAlgebra ℂ (p₁ i)]

set_option maxHeartbeats 9000000 in
/-- The same theorem with an arbitrary common split central character.

Blueprint: unitary_shimura.reductive_standard_modules
-/
theorem reductive_standard_modules [Module.Finite ℂ g]
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ z h Z, ν z (Q.adjoint h Z) = ν z Z) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (C : CartanChamber.{w₀} b R (A s) a i N)
    (F : CartanChamber.{w₁} b R (A t) (-a) i' M)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hd : ∀ y : Module.Dual ℝ X, (-ν o (C.H₀ (y,0)) + halfTrace (A s).r ((A s).t (C.H₀ (y,0))) -
      C.r (y,0)).re = -y ξ - y ρM)
    (hd' : ∀ y : Module.Dual ℝ X, (ν o (F.H₀ (y,0)) + halfTrace (A t).r ((A t).t (F.H₀ (y,0))) -
      F.r (y,0)).re = -y ξ - y ρM)
    (htPos : HasTemperedExponents P₀ R ρM (fun y ↦ dualLie hτ (C.H₀ (y,0))) (dualLie hτ '' N))
    (htNeg : HasTemperedExponents P₀ R ρM (fun y ↦ d (F.H₀ (y,0))) (d '' M))
    {negRoots posRoots : Set g} {b₀ : g}
    (hm : PositivePerturbation negRoots (-(e.b a)) (-b₀)) (hn : PositivePerturbation posRoots (e.b a) b₀)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (hF : ∀ t : ℝ, 0 < t → Nonempty (OppositeFrame.{w₂} P negRoots i (-(e.b a) + (t : ℂ) • (-b₀))))
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (j : leviSpace P₀ R → Ω)
    (hw : j ⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ = w)
    (α : ↥(relativeWalls P₀ R ξ) → Module.Dual ℂ Ω)
    (he : ∀ t y, α t (j y) = ((t.val y : ℝ) : ℂ))
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallStage.{u₀} (A i) (A k) ν (α r)))
    (B : ∀ i, Splitting e₁ (p₁ i))
    (hr : IsPairProjection P₁ P r) (hm₀ : IsPairProjection Q₁ Q m) (hι : e₁.i = e.i)
    (hp : ∀ i, ParabolicProjection r m (B i) (A i))
    (χ : LieCharacter ℂ l₁) (hχ : ∀ k Y, χ (Q₁.adjoint k Y) = χ Y)
    (hχ₀ : ∀ Y, χ (Q₁.embedding Y) = 0)
    (ν₁ : Ω → LieCharacter ℂ l₁) (c : Ω → LieCharacter ℂ g₁)
    (hc : ∀ z k X, c z (P₁.adjoint k X) = c z X) (hc₀ : ∀ z Y, c z (P₁.embedding Y) = 0)
    (hc' : ∀ i z Y, c z ((B i).j Y) = χ ((B i).r Y) + ν₁ z ((B i).r Y) -
      ν z (m ((B i).r Y))) :
    IsGKModule Q₁ τ (centralAction m χ d) ∧
    (joint τ (centralAction m χ d)).IsIrreducible ∧ Q₁.group.FiniteMultiplicities τ ∧
    (∀ z, (∀ k Y, ν₁ z (Q₁.adjoint k Y) = ν₁ z Y) ∧ (∀ Y, ν₁ z (Q₁.embedding Y) = 0)) ∧
    ∃ (σ : RelativeChamber P₀ R ξ → Ω → g₁ →ₗ⁅ℂ⁆ Module.End ℂ V₀)
      (q : RelativeChamber P₀ R ξ → IntertwiningMap ((ρ₀).comp e₁.i) τ)
      (h : ∀ i, IsCompactFamily P₁ (B i).j (B i).r ν₁ (fun _ ↦ centralAction m χ d)
        (σ i) (q i)) (D : ∀ i k, Hom ρ₀ (σ i o) ρ₀ (σ k o)),
      IsStandardSystem ρ₀ σ (fun i ↦ i.val) w o D ∧
      (∀ (n : ℕ) (u : ℕ → {g : P₀.weylGroup // ∀ i ∈ R, P₀.weylGroupToPerm g i ∈ b.support})
          (v : ℕ → P₀.weylGroup),
        (u 0).val = 1 → (∀ i < n, (u (i+1)).val = v i * (u i).val) →
        (inversions P₀ b (u n).val).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
        let F := fun i ↦ weylChambers hξ (u i)
        D (F 0) (F n) = string D F n) ∧
      let T := D s t
      IsGreatest {S : Subrepresentation (joint ρ₀ (σ s o)) | S ≠ ⊤} (T.ker _ _) ∧
      IsLeast {S : Subrepresentation (joint ρ₀ (σ t o)) | S ≠ ⊥} (T.range _ _) ∧
      (T.range _ _).toRepresentation.IsIrreducible ∧
      (∀ U : Hom ρ₀ (σ s o) ρ₀ (σ t o), ∃! z : ℂ, U = z • T) ∧
      IsHarishChandraModule P₁ ρ₀ (σ s o) ∧
      harishChandra P₁ (GK.submodule (X := ofActions ((h t).compatible o)) (T.range _ _)) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g₁)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap (joint ρ₀ (σ s o)) π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T v := by
  obtain ⟨σ,h,D,hD,_,hk,hi₀,_,hu,hV,_,hquot⟩ := frame_standard_modules s t A hτ
    ho hν hν₀ had C F hξ hd hd' htPos htNeg hm hn hi hi' hF hs ht j hw α he hl haff hop hstage
  have _ := @hquot E _ _
  choose q _ h₁ using fun i ↦ (h i).central hr hι (hp i) χ ν₁ c hc hc₀ (hc' i)
  let D₁ := fun i j ↦ centralHom r (c o) (D i j)
  have hcoc := hD.central hr.onto c
  have hmul : P₁.group.FiniteMultiplicities ρ₀ := by rw [hr.group]; exact hV.2.1
  refine ⟨hm₀.compatible hτ χ hχ hχ₀,central_simple hm₀.onto χ,?_,?_,
    _,q,h₁,D₁,hcoc,?_,?_⟩
  · rw [hm₀.group]
    exact had
  · exact fun z ↦ projected_character (B := B s) hm₀ χ (ν z) (ν₁ z) (c z)
      hχ hχ₀ (hν z) (hν₀ z) (hc z) (hc₀ z) (hc' s z)
  · exact fun n u v h₀ hu hℓ ↦
      weyl_product (w := fun i ↦ (u i).val) (v := v) (n := n)
        (Q := fun i ↦ weylChambers hξ (u i)) h₀ hu hℓ
        (fun i _ ↦ weylChambers_spec hξ _ (u i).property) D₁ hcoc.identity hcoc.product
  exact central_image hr.onto (c o) (D s t) ((h₁ s).compatible o) ((h₁ t).compatible o)
    hmul hk hi₀ hu

end Langlands.RealCoveringGroups.StandardIntegral
