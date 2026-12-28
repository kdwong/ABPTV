import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MonoformStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedHead

/-! # The image and Weyl products for general tempered standard modules -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l u u₂ : Type*}
  [LieRing u₂] [LieAlgebra ℂ u₂] [Group H] [Group K]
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
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ ζ ρM : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (hτ : IsGKModule Q τ d)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

universe u₀ w₀

local notation "Yℂ" => (Module.Dual ℝ X × Module.Dual ℝ X)

variable {ι : Type*} [Fintype ι] {X₀ : ι → g} {z : ι → P.group.Lie}
  {d₀ a₀ : ι → ι → ι → ℝ} {k₀ : ι}

set_option maxHeartbeats 8500000 in
/-- A common normalization on increasing intervals and the Langlands
quotient for arbitrary tempered data with the indicated duality.

Blueprint: unitary_shimura.cartan_standard_modules
-/
theorem cartan_standard_modules [Module.Finite ℂ g]
    (ho : Opposite (A s) (A t) a)
    (hν : ∀ z h Z, ν z (Q.adjoint h Z) = ν z Z) (hν₀ : ∀ z U, ν z (Q.embedding U) = 0)
    (had : Q.group.FiniteMultiplicities τ)
    (M₁ : Set l)
    (hM₁ : ∀ Y ∈ M₁, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
    (i : u →ₗ⁅ℂ⁆ g)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ ((A s).positiveDirections a ∪ e.b '' M₁))
    {H₂ : g} {S₀ : Finset g} {S : Submodule ℂ g} (hI : Osborne.IsIwasawa P i S H₂ S₀)
    (i₁ : u₂ →ₗ⁅ℂ⁆ l)
    (hi₁ : Submodule.span ℂ (Set.range i₁) = Submodule.span ℂ M₁)
    {H₁ : l} {S₁ : Finset l} {S' : Submodule ℂ l} (hJ : Osborne.IsIwasawa Q i₁ S' H₁ S₁)
    (hn₁ : ∀ Y ∈ S', Y ∈ i₁.range.normalizer)
    (hz : Casimir.IsCompactForm.{max κ γ v,_,_,_} P z)
    (ha : Casimir.IsAdapted P z X₀ d₀ a₀ k₀)
    (hX : ∀ k, ∃ Y, (A s).j Y = X₀ k - P.embedding (z k) ∧ (A s).r Y ∈ i₁.range.normalizer)
    (hspan : Casimir.HasIntegralSpan P z)
    (hH₂ : ∃ Y, (A s).j Y = H₂)
    (H₀ : Yℂ → l) {x : Module.Dual ℝ X} (h₀ : H₀ (x,0) = a)
    (hb : ∀ X : g, ∃ y W Z, X = e.b (H₀ y) + i W + P.embedding Z)
    (hx : IsParabolicallyPositive P₀.flip b.flip R x)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hζ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ζ))
    (hη : ∀ y, killingForm ℂ g (e.b a) (e.b (H₀ y)) = splitValue y ζ)
    {r : Yℂ → ℂ}
    (hshift : ∀ y : Module.Dual ℝ X, (-ν o (H₀ (y,0)) + halfTrace (A s).r ((A s).t (H₀ (y,0))) -
      r (y,0)).re = -y ξ - y ρM)
    (htemp : HasTemperedExponents P₀ R ρM (fun y ↦ dualLie hτ (H₀ (y,0)))
      (dualLie hτ '' M₁))
    (hwalls : ∀ j : b.support, Nonempty (MinimalWall.{w₀} P i (fun y ↦ e.b (H₀ y)) r
      (splitPull P₀ (RootPairing.weylGroup.ofIdx P₀ j))))
    {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra ℂ 𝔰] [FiniteDimensional ℂ 𝔰] [IsKilling ℂ 𝔰]
    {j₀ : 𝔰 →ₗ⁅ℂ⁆ g} {𝔱 : LieSubalgebra ℂ 𝔰} [𝔱.IsCartanSubalgebra]
    {Δ : 𝔱} {Z : Yℂ → 𝔱}
    (hZ : ∀ y, j₀ (Z y) = e.b (H₀ y))
    (href : IsCartanRefinement j₀ 𝔱 Δ i Z)
    (htcart : ∀ X : 𝔱, ∃ Y, (A s).j Y = j₀ X)
    (hn₀ : ∀ X : positiveRootSubalgebra 𝔱 Δ, ∃ Y, (A s).j Y = j₀ X)
    (hj : ∀ X : g, ∃ Y : 𝔰, ∀ Z, ⁅X - j₀ Y,j₀ Z⁆ = 0)
    (hK : ∀ k, ∃ a : 𝔰 →ₗ⁅ℂ⁆ 𝔰, (∀ X, P.adjoint k (j₀ X) = j₀ (a X)) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔰),
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp a) z.val = z.val)
    {Λ : Type*} [Countable Λ] (T : Λ → g) (γ₁ : Λ → Yℂ → ℂ)
    (hT : Submodule.span ℂ (Set.range i) = Submodule.span ℂ (Set.range T))
    (hγ₁ : ∀ k y, ⁅e.b (H₀ y),T k⁆ = γ₁ k y • T k)
    (hx' : ∀ k, ∃ 𝔱 : ℝ, 0 ≤ 𝔱 ∧ γ₁ k (x,0) = 𝔱)
    (hcoroot : ∃ Δ₀ : (IsKilling.rootSystem 𝔱).Base,
      IsCorootProjection b Δ₀ Z {X | ∃ Y, j₀ X = P.embedding Y})
    (c c' : PairEmbedding P P)
    (hk : ∀ k, c.i (c'.i k) = k) (hc : ∀ X, c.b (c'.b X) = X)
    (b₀ : H ≃* H) (t₀ : p t ≃ₗ⁅ℂ⁆ p s) (f : l →ₗ⁅ℂ⁆ l) (hin : Function.Injective f)
    (hH : ∀ h, c.i (e.i h) = e.i (b₀ h)) (ht₀ : ∀ Y, c.b ((A t).j Y) = (A s).j (t₀ Y))
    (hr : ∀ Y, (A s).r (t₀ Y) = f ((A t).r Y)) (hn : ∀ X, ν o (f X) = -(ν o X))
    (α₀ : (finitePart τ.dual).toSubmodule ≃ₗ[ℂ] E)
    (hα₀ : ∀ h x, α₀ (dual τ (b₀ h) x) = τ h (α₀ x))
    (hα₀' : ∀ X x, α₀ (dualLie hτ (f X) x) = d X (α₀ x))
    (hd : ∀ J : GK.{max κ γ v} P, P.group.FiniteMultiplicities J.compact →
      J.obj.ρ.IsIrreducible → Nonempty (Representation.Equiv J.obj.ρ
        ((joint (dual J.compact) (dualLie J.compatible)).comp (inclusion c.i c.b))))
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (j : leviSpace P₀ R → Ω)
    (hw : j ⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ = w)
    (α : ↥(relativeWalls P₀ R ξ) → Module.Dual ℂ Ω)
    (he : ∀ t y, α t (j y) = ((t.val y : ℝ) : ℂ))
    (hl : IsGradingLine e a (fun t : ℂ ↦ ν (t • w)))
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν z Y - ν 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallStage.{u₀} (A i) (A k) ν (α r))) :
    ∃ (σ : RelativeChamber P₀ R ξ → Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
      (h : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A i).j (A i).r
        ν (fun _ ↦ d) (σ i) ev₀) (D : ∀ i k, Hom ρ₀ (σ i o) ρ₀ (σ k o)),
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
      IsHarishChandraModule P ρ₀ (σ s o) ∧
      harishChandra P (GK.submodule (X := ofActions ((h t).compatible o)) (T.range _ _)) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap (joint ρ₀ (σ s o)) π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T v := by
  obtain ⟨hV,hD,hm,_⟩ := tempered_head (ν o) hτ hM₁ hi ho hl (hν o) (hν₀ o) had
    hI hH₂ i₁ hi₁ hJ hn₁ hz ha hX hspan H₀ h₀ hb hx hξ hζ hη hshift htemp hwalls
    hZ href htcart hn₀ hj hK T γ₁ hT hγ₁ hx' hcoroot
  exact monoform_standard_modules s t A hτ ho hν hν₀ had hm hD.2.2 hV.2.2
    c c' hk hc b₀ t₀ f hin hH ht₀ hr hn α₀ hα₀ hα₀' hd
    hξ hs ht j hw α he hl haff hop hstage

end Langlands.RealCoveringGroups.StandardIntegral
