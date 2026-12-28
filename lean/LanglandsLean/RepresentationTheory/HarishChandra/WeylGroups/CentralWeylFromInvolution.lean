import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.ReductiveWeylFactorization
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaOfInvolution
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberHalfSumExists
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.MatchNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.PrescribeTransport

/-! # Prescribing the long operator with an arbitrary split central character -/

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
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ : X}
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

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

local notation "Ω₀" => (ℂ ⊗[ℝ] (leviSpace P₀ R))

set_option maxHeartbeats 20500000 in
/-- The central scalar leaves all normalized adjacent maps unchanged on the compact
space, even with a prescribed long operator.

Blueprint: unitary_shimura.central_weyl_from_involution
-/
theorem central_weyl_from_involution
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
    {L : Type*} [Group L] {r₀ : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r₀ k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q₁ r₀ τ d₁)
    (htemp : ∀ ρM, IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM →
      HasTemperedExponents P₀ R ρM (fun y ↦ d₁ (n (C.H₀ (y,0)))) ((d₁.comp n) '' N))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (P₀.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (hf : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (P₀.root j)) ∧
      ∀ V ∈ Set.range i', V ≠ 0 → ∀ z : ℂ, ⁅e.b (F.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (hθ : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    {σ₀ : g →ₗ⋆[ℂ] g} (hσ₀ : Function.Involutive σ₀) (hb : ∀ X Y, σ₀ ⁅X,Y⁆ = ⁅σ₀ X,σ₀ Y⁆)
    (had : ∀ x k, σ₀ (P.adjoint (m₀.a k)⁻¹ (e.b (C.H₀ (x,0)))) =
      P.adjoint (m₀.a k)⁻¹ (e.b (C.H₀ (x,0))))
    (hreal : ∀ j, σ₀ (P.embedding (Z j)) = P.embedding (Z j))
    (hk : ∀ k, ∃ l, m₀.a l = e.i (r₀ k))
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallLevi.{u₀} (A i) (A k) (splitExtension C.inducingDirection) (complexWall r.val))) :
    let U := fun i ↦ induction (B₁ i).r ν₁ τ d₁ P₁ e₁.i (B₁ i).j
    let o : Ω₀ := 1 ⊗ₜ[ℝ] (⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ : leviSpace P₀ R)
    ∃ (μ : Ω₀ → LieCharacter ℂ (ℂ ⊗[ℝ] l₀)) (η : Ω₀ → LieCharacter ℂ (ℂ ⊗[ℝ] l₁)),
      μ o = ν₁.comp n ∧ η o = ν₁ ∧
      (∀ z Y, η z Y = ν₁ Y + μ z (m Y) - ν₁ (n (m Y))) ∧
      ∃ (σ : RelativeChamber P₀ R ξ → Ω₀ → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
        (_f : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A i).j (A i).r
          μ (fun _ ↦ d₁.comp n) (σ i) ev₀)
        (π : RelativeChamber P₀ R ξ → Ω₀ → g₁ →ₗ⁅ℂ⁆ Module.End ℂ V₀)
        (q : RelativeChamber P₀ R ξ → IntertwiningMap ((ρ₀).comp e₁.i) τ)
        (_h : ∀ i, IsCompactFamily P₁ (B₁ i).j (B₁ i).r η (fun _ ↦ d₁) (π i) (q i))
        (a' : ∀ i, (joint ρ₀ (π i o)).Equiv (U i).obj.ρ),
        (∀ i v, q i v = ev₀ v) ∧
        (∀ i v, compact_evaluation P₁ e₁.i (B₁ i).j (B₁ i).r ν₁ τ d₁ (a' i v) = ev₀ v) ∧
        (∀ i, harishChandra P₁ (U i)) ∧
        (∃ T : IntertwiningMap (U s).obj.ρ (U t).obj.ρ, T ≠ 0) ∧
        ∀ T : IntertwiningMap (U s).obj.ρ (U t).obj.ρ, T ≠ 0 →
          IsGreatest {V : Subrepresentation (U s).obj.ρ | V ≠ ⊤} (T.ker _ _) ∧
          T.ker _ _ = (U s).radical ∧ T.range _ _ = (U t).socle ∧
          (T.range _ _).toRepresentation.IsIrreducible ∧
          (∀ V : IntertwiningMap (U s).obj.ρ (U t).obj.ρ, ∃! c : ℂ, V = c • T) ∧
          ((s = t → ∀ v, T (a' s v) = a' t v) →
            ∃ (F : ∀ i j, Hom ρ₀ (σ i o) ρ₀ (σ j o))
              (F₁ : ∀ i j, Hom ρ₀ (π i o) ρ₀ (π j o)),
              IsStandardSystem ρ₀ σ (fun i ↦ i.val) o o F ∧
              IsStandardSystem ρ₀ π (fun i ↦ i.val) o o F₁ ∧
              (∀ i j : RelativeChamber P₀ R ξ, i.val ⊆ j.val → ∀ v, F₁ i j v = F i j v) ∧
              (∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
                ∃ B : WallStage.{u₀} (A i) (A j) μ (complexWall k.val),
                  B.Induces (d₁.comp n) (σ i) (σ j) ev₀ ev₀ o (F i j)) ∧
              let B := fun i j ↦ transport (a' i) (a' j) 1 (F₁ i j)
              B s t = T ∧ (∀ i, B i i = IntertwiningMap.id _) ∧
              (∀ i j : RelativeChamber P₀ R ξ, i.val ⊆ j.val → B i j ≠ 0) ∧
              (∀ i j k : RelativeChamber P₀ R ξ, i.val ⊆ j.val → j.val ⊆ k.val →
                B i k = (B j k).comp (B i j)) ∧
              ∀ (n : ℕ) (u v : ℕ → P₀.weylGroup) (L : ℕ → RelativeChamber P₀ R ξ),
                u 0 = 1 → (∀ i < n, u (i+1) = v i * u i) →
                (inversions P₀ b (u n)).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
                (∀ i ≤ n, IsWeylChamber P₀ R ξ b (u i) (L i)) →
                B (L 0) (L n) = string B L n) := by
  intro U o
  obtain ⟨_,_,S,_,_,_,hG,hA,_,h₁,h₂,⟨W⟩⟩ :=
    C.restricted_iwasawa_of_involution F hneg hc hf m₀ hz θ hi hK hθ hσ₀ hb had hreal
  obtain ⟨ρM,hρ,_⟩ := C.exists_unique_half_sum ho W hA h₁
  have hk' (k) : ∃ l, S.compact.a l = e.i (r₀ k) := by
    change e.i (r₀ k) ∈ Set.range S.compact.a
    rw [hG]
    exact hk k
  obtain ⟨hir,hE₀,χ,hχs,eq⟩ := central_unitary_restriction hm₀ hn hE
  obtain ⟨hν,hν₀⟩ := hm₀.restrict_character ν₁ hν₁ hν₁₀
  obtain ⟨μ,hμ',_,σ,f,U₀,hU,_,hC,hwall,hker,him,hu⟩ :=
    tempered_standard_system s t A (ν₁.comp n) ho hstab hν hν₀ C F hξ hμ hRe hneg hρ
      hd hZ hN hE₀ (htemp ρM hρ) W hA hk' h₁ h₂ hs ht hop hstage
  obtain ⟨η,hη,hvar,π,q,hf',D,hq,heq,hD,hC₁,hK₁,hR₁,hu₁⟩ :=
    central_parabolic_system hr hι hj hj' hpp hop χ hχs eq ν₁ hμ' f hU hC s t hker him hu
  have he (j : RelativeChamber P₀ R ξ) :
      ∃ α : (joint ρ₀ (π j o)).Equiv (U j).obj.ρ,
        ∀ v, compact_evaluation P₁ e₁.i (B₁ j).j (B₁ j).r ν₁ τ d₁ (α v) = ev₀ v := by
    have h := (hf' j).equiv (B₁ j).sum o
    rw [hη] at h
    obtain ⟨α,hα⟩ := h
    exact ⟨α,fun v ↦ (hα v).trans (hq j v)⟩
  choose α hα using he
  have hc' (j) := GK.harish_chandra_equiv (U j) (hC₁ j) (α j)
  have hst (j : RelativeChamber P₀ R ξ) : s.val ⊆ j.val := by rw [hs]; exact Finset.empty_subset _
  have hn' := (hD.transfer α).2.1 s t (hst t)
  refine ⟨μ,η,hμ',hη,hvar,σ,f,π,q,hf',α,hq,hα,hc',⟨_,hn'⟩,fun T hT ↦ ?_⟩
  obtain ⟨hK',hR',hS,hL⟩ := transfer_line (α s) (α t) (D s t) hK₁ hR₁ hu₁ T hT
  refine ⟨hK',((U s).radical_eq _ hK').symm,((U t).socle_eq _ hR').symm,hS,hL,fun hzero ↦ ?_⟩
  obtain ⟨F₁,hF₁,he₁,ha,hb',hprod⟩ := hD.prescribe_transport s t hst hu₁ α T hT hzero
  obtain ⟨F',hF',he'⟩ := hU.match_normalization hD (fun i j _ ↦ heq i j) s hst hF₁
  refine ⟨F',F₁,hF',hF₁,he',?_,he₁,ha,hb',hprod,?_⟩
  · intro i j k hij he
    obtain ⟨B,_⟩ := hwall i j k hij he
    have hy := (mem_leviSpace P₀ R ξ).mpr hξ.2.1
    exact ⟨B,B.factor (α := fun k : ↥(relativeWalls P₀ R ξ) ↦ complexWall k.val) (i := k)
      (complexWall_one hy) hE₀.1.1 hE₀.1.2.1 (f i) (f j) (hC i).2.2
      (hF'.regular i j hij).2.2⟩
  intro n u v L h₀ hm hl hL'
  exact weyl_product (w := u) (v := v) (n := n) (Q := L) h₀ hm hl hL'
    (fun i j ↦ transport (α i) (α j) 1 (F₁ i j)) ha hprod

end Langlands.RealCoveringGroups.StandardIntegral
