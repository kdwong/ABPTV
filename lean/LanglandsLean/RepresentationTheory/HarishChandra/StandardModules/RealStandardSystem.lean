import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MetricPresentation
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.OppositePresentation
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationChamber
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TemperedStandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanArrangement
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RegradeCartan
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaOfInvolution
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberHalfSumExists

/-! # Standard operators from a single pair of opposite parabolics -/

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

set_option maxHeartbeats 16500000 in
/-- Construct all chamber parabolics and the rational system. The compact laws at
the two ends use the original parabolic presentations.

Blueprint: unitary_shimura.real_standard_system
-/
theorem real_standard_system
    (ho : Opposite A B a)
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hν : ∀ k X, ν (Q.adjoint k X) = ν X) (hν₀ : ∀ U, ν (Q.embedding U) = 0)
    (C : CartanPresentation b R A a i N)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hRe : ∀ y, (ν (C.H₀ (y,0))).re = y ξ)
    {L : Type*} [Group L] {r : L →* H}
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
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
    (hk : ∀ k, ∃ l, m.a l = e.i (r k)) :
    let o : Ω₀ := 1 ⊗ₜ[ℝ] (⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ : leviSpace P₀ R)
    ∃ s t : RelativeChamber P₀ R ξ, s.val = ∅ ∧ t.val = Finset.univ ∧
      ∃ (G : RelativeChamber P₀ R ξ → LieSubalgebra ℂ g) (A' : ∀ i, Splitting e (G i)),
        (∀ i : RelativeChamber P₀ R ξ, ∀ v, (∀ r : ↥(relativeWalls P₀ R ξ), r.val v ≠ 0) →
          (∀ r : ↥(relativeWalls P₀ R ξ), r ∈ i.val ↔ r.val v < 0) →
          (A' i).IsGradedBy (C.inducingDirection v)) ∧
        Opposite (A' s) (A' t) a ∧ (∀ i, ∃ k c, Opposite (A' i) (A' k) c) ∧
        ∃ μ : Ω₀ → LieCharacter ℂ (ℂ ⊗[ℝ] l₀), μ o = ν ∧
          (∀ z Y, μ z Y = ν Y +
            killingForm ℂ g (e.b (splitExtension C.inducingDirection (z-o))) (e.b Y)) ∧
          ∃ (σ : RelativeChamber P₀ R ξ → Ω₀ → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
            (_f : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A' i).j (A' i).r
              μ (fun _ ↦ d) (σ i) ev₀) (U : ∀ i k, Hom ρ₀ (σ i o) ρ₀ (σ k o)),
            IsCompactFamily (ρ := ρ₀) (i := e.i) P A.j A.r μ (fun _ ↦ d) (σ s) ev₀ ∧
            IsCompactFamily (ρ := ρ₀) (i := e.i) P B.j B.r μ (fun _ ↦ d) (σ t) ev₀ ∧
            IsStandardSystem ρ₀ σ (fun i ↦ i.val) o o U ∧
            (∀ i, IsGenericAlong o {z | (joint ρ₀ (σ i z)).IsIrreducible}) ∧
            (∀ i, IsHarishChandraModule P ρ₀ (σ i o)) ∧
            (∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
              ∃ B : WallStage.{γ} (A' i) (A' j) μ (complexWall k.val),
                B.Induces d (σ i) (σ j) ev₀ ev₀ o (U i j)) ∧
            IsGreatest {V : Subrepresentation (joint ρ₀ (σ s o)) | V ≠ ⊤} ((U s t).ker _ _) ∧
            IsLeast {V : Subrepresentation (joint ρ₀ (σ t o)) | V ≠ ⊥} ((U s t).range _ _) ∧
            ∀ T : Hom ρ₀ (σ s o) ρ₀ (σ t o), ∃! c : ℂ, T = c • (U s t) := by
  obtain ⟨c,D₁,hH,hD,hμ,ho₁,hSt,hback⟩ := C.metric_presentation ho hξ θ hθ
  have hstab₁ (k) (h : P.adjoint k (e.b c) = e.b c) : ∃ h, k = e.i h :=
    hstab k ((hSt k).mp h)
  rw [← hH] at hRe hZ htemp hc hθ had
  rw [← hD]
  obtain ⟨M,F,hneg,hopp⟩ := D₁.opposite ho₁ hc θ hi hK hθ
  obtain ⟨δ,hδ,hpos⟩ := id hc
  have hf : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (P₀.root j)) ∧
      ∀ V ∈ Set.range (θ.toLieHom.comp i), V ≠ 0 → ∀ z : ℂ,
        ⁅e.b (F.H₀ (δ,0)),V⁆ = z • V → 0 < z.re := ⟨δ,hδ,hopp δ hpos⟩
  obtain ⟨C₀,rfl⟩ := D₁.chamber hc m hz θ hi hK hθ hσ₀ hb had hreal
  obtain ⟨F₀,rfl⟩ := F.chamber hf m hz θ hi hK
    (fun v ↦ by rw [hneg,map_neg,map_neg,hθ]) hσ₀ hb
    (fun v k ↦ by rw [hneg,map_neg,map_neg,map_neg,had]) hreal
  intro o
  obtain ⟨_,D₀,S,_,_,hr₀,hG,hA,_,h₁,h₂,⟨W⟩⟩ :=
    C₀.restricted_iwasawa_of_involution F₀ hneg hc hf m hz θ hi hK hθ hσ₀ hb had hreal
  have hD₀ (j) : σ₀ (P.embedding (D₀ j)) = P.embedding (D₀ j) := by
    obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hr₀ j)
    rw [← he]
    simp only [map_sum,← Complex.coe_smul,map_smul,map_smulₛₗ,Complex.conj_ofReal,hreal]
  obtain ⟨ρM,hρ,_⟩ := C₀.exists_unique_half_sum ho₁ W hA h₁
  have hk' (k) : ∃ l, S.compact.a l = e.i (r k) := by
    change e.i (r k) ∈ Set.range S.compact.a
    rw [hG]
    exact hk k
  obtain ⟨s,t,hs,ht,T,U,hg,hoU,hop,hstage⟩ :=
    C₀.arrangement F₀ ho₁ hstab₁ hμ W hA hneg h₁ h₂ hd hk' θ hK hθ hc hi hσ₀ hb
      (fun y ↦ by simpa using had y 1) S.span hD₀
  obtain ⟨C',hc'⟩ := C₀.regrade ho₁ hoU
  obtain ⟨F',hf'⟩ := F₀.regrade ho₁.symm hoU.symm
  have he := C₀.same_directions C' hc'
  rw [← he] at hstage
  obtain ⟨μ,h₀,hvar,σ,f,D,hD,hgen,hC,hF,hker,him,hu⟩ :=
    tempered_standard_system s t U ν hoU hstab₁ hν hν₀ C' F' hξ
      (by rw [hc'];exact hμ) (by rw [hc'];exact hRe)
      (by rw [hc',hf'];exact hneg) (ρM := ρM) (by rw [hc'];exact hρ)
      hd (by rw [hc'];exact hZ) hN hE (by rw [hc'];exact htemp ρM hρ)
      W (by rw [hc'];exact hA) hk' h₁ h₂ hs ht hop hstage
  rw [he] at hvar
  have ho' := hback hoU
  refine ⟨s,t,hs,ht,T,U,hg,ho',hop,μ,h₀,hvar,σ,f,D,?_,?_,hD,hgen,hC,hF,hker,him,hu⟩
  · exact (f s).change_grading ho'.isGradedBy ho.isGradedBy
  · exact (f t).change_grading ho'.symm.isGradedBy ho.symm.isGradedBy

end Langlands.RealCoveringGroups.StandardIntegral
