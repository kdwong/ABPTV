import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RealStandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CompactLeviStabilizer
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardEndpoints
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylEndpoints

/-! # Factorization with the original end modules and a prescribed long value -/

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

variable {K : Type κ} {g : Type γ} {E : Type v} {H l₀ u : Type*}
  [Group H] [Group K]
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
  {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e p} {B : Splitting e q}
  (ν : LieCharacter ℂ (ℂ ⊗[ℝ] l₀))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}
variable {i : u →ₗ⁅ℂ⁆ g} {N : Set (ℂ ⊗[ℝ] l₀)}

local notation "Ω₀" => (ℂ ⊗[ℝ] (leviSpace P₀ R))

set_option maxHeartbeats 3400000 in
/-- The image of any nonzero long operator is the irreducible Langlands
quotient. A single normalization realizes all the Weyl factorizations.

Blueprint: unitary_shimura.real_weyl_factorization
-/
theorem real_weyl_factorization
    (ho : Opposite A B a)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (C : CartanPresentation b R A a i N)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hRe : ∀ y, (ν (C.H₀ (y,0))).re = y ξ)
    {L : Type*} [Group L] {r : L →* H}
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q r τ d)
    (htemp : ∀ ρM, IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM →
      HasTemperedExponents P₀ R ρM (fun y ↦ d (C.H₀ (y,0))) (d '' N))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (P₀.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (m : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (hθ : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    {σ₀ : g →ₗ⋆[ℂ] g} (hσ₀ : Function.Involutive σ₀) (hb : ∀ X Y, σ₀ ⁅X,Y⁆ = ⁅σ₀ X,σ₀ Y⁆)
    (had : ∀ x k, σ₀ (P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0)))) =
      P.adjoint (m.a k)⁻¹ (e.b (C.H₀ (x,0))))
    (hreal : ∀ j, σ₀ (P.embedding (Z j)) = P.embedding (Z j))
    (hL : Set.range (e.i.comp r) =
      {k | k ∈ Set.range m.a ∧ P.adjoint k (e.b a) = e.b a}) :
    let I := induction A.r ν τ d P e.i A.j
    let O := induction B.r ν τ d P e.i B.j
    let o : Ω₀ := 1 ⊗ₜ[ℝ] (⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ : leviSpace P₀ R)
    ∃ s t : RelativeChamber P₀ R ξ, s.val = ∅ ∧ t.val = Finset.univ ∧
      ∃ (G : RelativeChamber P₀ R ξ → LieSubalgebra ℂ g) (A' : ∀ i, Splitting e (G i)),
        (∀ i : RelativeChamber P₀ R ξ, ∀ v, (∀ r : ↥(relativeWalls P₀ R ξ), r.val v ≠ 0) →
          (∀ r : ↥(relativeWalls P₀ R ξ), r ∈ i.val ↔ r.val v < 0) →
          (A' i).IsGradedBy (C.inducingDirection v)) ∧
        ∃ μ : Ω₀ → LieCharacter ℂ (ℂ ⊗[ℝ] l₀), μ o = ν ∧
          (∀ z Y, μ z Y = ν Y +
            killingForm ℂ g (e.b (splitExtension C.inducingDirection (z-o))) (e.b Y)) ∧
          ∃ (σ : RelativeChamber P₀ R ξ → Ω₀ → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
            (_f : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A' i).j (A' i).r
              μ (fun _ ↦ d) (σ i) ev₀)
            (α : (joint ρ₀ (σ s o)).Equiv I.obj.ρ)
            (β : (joint ρ₀ (σ t o)).Equiv O.obj.ρ),
            (∀ v, compact_evaluation P e.i A.j A.r ν τ d (α v) = ev₀ v) ∧
            (∀ v, compact_evaluation P e.i B.j B.r ν τ d (β v) = ev₀ v) ∧
            harishChandra P I ∧ harishChandra P O ∧
            (∀ i, harishChandra P (induction (A' i).r ν τ d P e.i (A' i).j)) ∧
            (∃ T : IntertwiningMap I.obj.ρ O.obj.ρ, T ≠ 0) ∧
            ∀ T : IntertwiningMap I.obj.ρ O.obj.ρ, T ≠ 0 →
              IsGreatest {V : Subrepresentation I.obj.ρ | V ≠ ⊤} (T.ker _ _) ∧
              IsLeast {V : Subrepresentation O.obj.ρ | V ≠ ⊥} (T.range _ _) ∧
              T.ker _ _ = I.radical ∧ T.range _ _ = O.socle ∧
              (T.range _ _).toRepresentation.IsIrreducible ∧
              (∀ V : IntertwiningMap I.obj.ρ O.obj.ρ, ∃! c : ℂ, V = c • T) ∧
              ((s = t → ∀ v, T (α v) = β v) →
                ∃ F : ∀ i j, Hom ρ₀ (σ i o) ρ₀ (σ j o),
                  IsStandardSystem ρ₀ σ (fun i ↦ i.val) o o F ∧
                  transport α β 1 (F s t) = T ∧
                  (∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
                    ∃ B : WallStage.{γ} (A' i) (A' j) μ (complexWall k.val),
                      B.Induces d (σ i) (σ j) ev₀ ev₀ o (F i j)) ∧
                  ∀ (n : ℕ) (u v : ℕ → P₀.weylGroup) (L : ℕ → RelativeChamber P₀ R ξ),
                    u 0 = 1 → (∀ i < n, u (i+1) = v i * u i) →
                    (inversions P₀ b (u n)).ncard =
                      ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
                    (∀ i ≤ n, IsWeylChamber P₀ R ξ b (u i) (L i)) →
                    F (L 0) (L n) = string (V := fun _ ↦ V₀) (π := fun i ↦ joint ρ₀ (σ i o)) F L n ∧
                    (L 0 = s → L n = t → ∀ v,
                      β (string (V := fun _ ↦ V₀) (π := fun i ↦ joint ρ₀ (σ i o)) F L n v) = T (α v))) := by
  intro I O o
  have hrealA (u) : σ₀ (P.adjoint (m.a u)⁻¹ (e.b a)) = P.adjoint (m.a u)⁻¹ (e.b a) := by
    rw [← C.h₀]
    exact had _ u
  obtain ⟨hk,hd,hstab⟩ := m.levi_stabilizer ho.fixed hrealA hL
  obtain ⟨s,t,hs,ht,G,U,hg,_,_,μ,h₀,hvar,σ,f,D,fA,fB,hD,_,hC,hF,hker,him,hu⟩ :=
    real_standard_system ν ho hstab hν hν₀ C hξ hRe hd hZ hN hE htemp
      hc m hz θ hi hK hθ hσ₀ hb had hreal hk
  have h₁ := fA.equiv A.sum o
  have h₂ := fB.equiv B.sum o
  rw [h₀] at h₁ h₂
  obtain ⟨α,hα⟩ := h₁
  obtain ⟨β,hβ⟩ := h₂
  have hst (i : RelativeChamber P₀ R ξ) : s.val ⊆ i.val := by
    rw [hs]
    exact Finset.empty_subset _
  obtain ⟨hne,hend⟩ := hD.end_modules s t hst hker him hu I O α β
  refine ⟨s,t,hs,ht,G,U,hg,μ,h₀,hvar,σ,f,α,β,hα,hβ,GK.harish_chandra_equiv I (hC s) α,
    GK.harish_chandra_equiv O (hC t) β,?_,hne,fun T hT ↦ ?_⟩
  · intro j
    have hj := (f j).equiv (U j).sum o
    rw [h₀] at hj
    exact GK.harish_chandra_equiv (induction (U j).r ν τ d P e.i (U j).j) (hC j) hj.choose
  obtain ⟨h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hend T hT
  refine ⟨h₃,h₄,h₅,h₆,h₇,h₈,fun hzero ↦ ?_⟩
  obtain ⟨F,hF',he⟩ := h₉ hzero
  refine ⟨F,hF',he,?_,?_⟩
  · intro i j k hij heq
    obtain ⟨B,_⟩ := hF i j k hij heq
    have hy := (mem_leviSpace P₀ R ξ).mpr hξ.2.1
    exact ⟨B,B.factor (α := fun k : ↥(relativeWalls P₀ R ξ) ↦ complexWall k.val) (i := k) (complexWall_one hy)
      hE.1.1 hE.1.2.1 (f i) (f j) (hC i).2.2 (hF'.regular i j hij).2.2⟩
  exact weyl_endpoints (b := b) s t hF' α β T he

end Langlands.RealCoveringGroups.StandardIntegral
