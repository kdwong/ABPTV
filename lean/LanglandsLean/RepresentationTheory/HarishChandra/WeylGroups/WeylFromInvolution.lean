import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AlgebraicWeylFactorization
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongFromInvolution
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PrescribedWeyl

/-! # All length-additive factorizations of a prescribed long intertwiner -/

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
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))
  (ν : LieCharacter ℂ (ℂ ⊗[ℝ] l₀))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

universe u₀ w₀ w₁

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}
variable {i : u →ₗ⁅ℂ⁆ g} {i' : u' →ₗ⁅ℂ⁆ g} {N M : Set (ℂ ⊗[ℝ] l₀)}

local notation "Ω₀" => (ℂ ⊗[ℝ] (leviSpace P₀ R))

set_option maxHeartbeats 16500000 in
/-- One rational system gives the prescribed operator along every admissible
reduced expression. Each adjacent factor comes from the wall Levi.

Blueprint: unitary_shimura.weyl_from_involution
-/
theorem weyl_from_involution
    (ho : Opposite (A s) (A t) a)
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (C : CartanChamber.{w₀} b R (A s) a i N)
    (F : CartanChamber.{w₁} b R (A t) (-a) i' M)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hμ : ∀ y, killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0))) = (y ξ : ℂ))
    (hRe : ∀ y, (ν (C.H₀ (y,0))).re = y ξ)
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    {L : Type*} [Group L] {r : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q r τ d)
    (htemp : ∀ ρM, IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM →
      HasTemperedExponents P₀ R ρM (fun y ↦ d (C.H₀ (y,0))) (d '' N))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (P₀.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (hf : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (P₀.root j)) ∧
      ∀ V ∈ Set.range i', V ≠ 0 → ∀ z : ℂ, ⁅e.b (F.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (m : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (hθ : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    {σ₀ : g →ₗ⋆[ℂ] g} (hσ₀ : Function.Involutive σ₀) (hb : ∀ X Y, σ₀ ⁅X,Y⁆ = ⁅σ₀ X,σ₀ Y⁆)
    (had : ∀ x k, σ₀ (P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0)))) =
      P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0))))
    (hreal : ∀ j, σ₀ (P.embedding (Z j)) = P.embedding (Z j))
    (hk : ∀ k, ∃ l, m.a l = e.i (r k))
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallLevi.{u₀} (A i) (A k) (splitExtension C.inducingDirection) (complexWall r.val))) :
    let U := fun i ↦ induction (A i).r ν τ d P e.i (A i).j
    let o : Ω₀ := 1 ⊗ₜ[ℝ] (⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ : leviSpace P₀ R)
    ∃ μ : Ω₀ → LieCharacter ℂ (ℂ ⊗[ℝ] l₀), μ o = ν ∧
      (∀ z Y, μ z Y = ν Y +
        killingForm ℂ g (e.b (splitExtension C.inducingDirection (z-o))) (e.b Y)) ∧
      ∃ (σ : RelativeChamber P₀ R ξ → Ω₀ → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
        (_f : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A i).j (A i).r
          μ (fun _ ↦ d) (σ i) ev₀)
        (a' : ∀ i, (joint ρ₀ (σ i o)).Equiv (U i).obj.ρ),
        (∀ i v, compact_evaluation P e.i (A i).j (A i).r ν τ d (a' i v) = ev₀ v) ∧
        (∀ i, harishChandra P (U i)) ∧
        (∃ T : IntertwiningMap (U s).obj.ρ (U t).obj.ρ, T ≠ 0) ∧
        ∀ T : IntertwiningMap (U s).obj.ρ (U t).obj.ρ, T ≠ 0 →
          IsGreatest {V : Subrepresentation (U s).obj.ρ | V ≠ ⊤} (T.ker _ _) ∧
          T.ker _ _ = (U s).radical ∧ T.range _ _ = (U t).socle ∧
          (T.range _ _).toRepresentation.IsIrreducible ∧
          (∀ V : IntertwiningMap (U s).obj.ρ (U t).obj.ρ, ∃! c : ℂ, V = c • T) ∧
          ((s = t → ∀ v, T (a' s v) = a' t v) →
            ∃ F : ∀ i j, Hom ρ₀ (σ i o) ρ₀ (σ j o),
              IsStandardSystem ρ₀ σ (fun i ↦ i.val) o o F ∧
              (∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
                ∃ B : WallStage.{u₀} (A i) (A j) μ (complexWall k.val),
                  B.Induces d (σ i) (σ j) ev₀ ev₀ o (F i j)) ∧
              let B := fun i j ↦ transport (a' i) (a' j) 1 (F i j)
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
    C.restricted_iwasawa_of_involution F hneg hc hf m hz θ hi hK hθ hσ₀ hb had hreal
  obtain ⟨ρM,hρ,_⟩ := C.exists_unique_half_sum ho W hA h₁
  have hk' (k) : ∃ l, S.compact.a l = e.i (r k) := by
    change e.i (r k) ∈ Set.range S.compact.a
    rw [hG]
    exact hk k
  obtain ⟨μ,h₀,hvar,σ,f,D,hD,_,hC,hF,hker,him,hu⟩ :=
    tempered_standard_system s t A ν ho hstab hν hν₀ C F hξ hμ hRe hneg hρ
      hd hZ hN hE (htemp ρM hρ) W hA hk' h₁ h₂ hs ht hop hstage
  have he (j : RelativeChamber P₀ R ξ) :
      ∃ α : (joint ρ₀ (σ j o)).Equiv (U j).obj.ρ,
        ∀ v, compact_evaluation P e.i (A j).j (A j).r ν τ d (α v) = ev₀ v := by
    have h := (f j).equiv (A j).sum o
    rw [h₀] at h
    exact h
  choose α hα using he
  have hc' (j) := GK.harish_chandra_equiv (U j) (hC j) (α j)
  have hst : s.val ⊆ t.val := by rw [hs]; exact Finset.empty_subset _
  have hn := (hD.transfer α).2.1 s t hst
  refine ⟨μ,h₀,hvar,σ,f,α,hα,hc',⟨_,hn⟩,fun T hT ↦ ?_⟩
  obtain ⟨h₃,h₄,h₅,h₆⟩ := transfer_line (α s) (α t) (D s t) hker him hu T hT
  refine ⟨h₃,((U s).radical_eq _ h₃).symm,((U t).socle_eq _ h₄).symm,h₅,h₆,fun hzero ↦ ?_⟩
  have hy := (mem_leviSpace P₀ R ξ).mpr hξ.2.1
  have hwall (i j : RelativeChamber P₀ R ξ) k (hij : i.val ⊆ j.val)
      (heq : j.val \ i.val = {k}) :
      Nonempty (WallStage.{u₀} (A i) (A j) μ (complexWall k.val)) := by
    obtain ⟨B,_⟩ := hF i j k hij heq
    exact ⟨B⟩
  exact prescribed_weyl (b := b) s t A hE.1.1 hE.1.2.1 hs f hD hu
    (fun i ↦ (hC i).2.2) (fun k ↦ complexWall k.val) (complexWall_one hy)
    hwall α T hT hzero

end Langlands.RealCoveringGroups.StandardIntegral
