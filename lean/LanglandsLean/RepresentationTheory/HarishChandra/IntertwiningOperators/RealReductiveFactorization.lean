import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RealStandardSystem
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CompactLeviStabilizer
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CentralUnitaryRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylEndpoints
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CentralParabolicSystem
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LiftParabolicFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.MatchNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardEndpoints

/-! # The two given end modules, including the split centre -/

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
  {τ : Representation ℂ H E}
  {a : (ℂ ⊗[ℝ] l₀)}

variable {ι₀ : Type} {X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ : X}
variable
  {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e p} {B : Splitting e q}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}
variable {i : u →ₗ⁅ℂ⁆ g} {N : Set (ℂ ⊗[ℝ] l₀)}

variable {g₁ l₁ : Type*} [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing l₁] [LieAlgebra ℝ l₁]
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H (ℂ ⊗[ℝ] l₁)}
  {e₁ : PairEmbedding Q₁ P₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {m : (ℂ ⊗[ℝ] l₁) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] l₀)}
  {p₁ q₁ : Type*} [LieRing p₁] [LieAlgebra ℂ p₁] [LieRing q₁] [LieAlgebra ℂ q₁]
  {A₁ : Splitting e₁ p₁} {B₁ : Splitting e₁ q₁} {a₁ : ℂ ⊗[ℝ] l₁}
  {u₁ : g →ₗ⁅ℂ⁆ g₁} {n : (ℂ ⊗[ℝ] l₀) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] l₁)}
  {d₁ : (ℂ ⊗[ℝ] l₁) →ₗ⁅ℂ⁆ Module.End ℂ E} [(joint τ d₁).IsIrreducible]

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation
local notation "ev₀" => (CompactInduction.evaluation P.group e.i τ)

local notation "Ω₀" => (ℂ ⊗[ℝ] (leviSpace P₀ R))

set_option maxHeartbeats 8400000 in
/-- Normalize all admissible products simultaneously on the original opposite inductions.
The split centre acts by an arbitrary fixed scalar character.

Blueprint: unitary_shimura.real_reductive_factorization
-/
theorem real_reductive_factorization
    (ν₁ : LieCharacter ℂ (ℂ ⊗[ℝ] l₁))
    (hr : IsCentralSplitting P₁ P r u₁) (hm₀ : IsCentralSplitting Q₁ Q m n) (hι : e₁.i = e.i)
    (hj : ∀ Y, e₁.b (n Y) = u₁ (e.b Y)) (hj' : ∀ X, r (e₁.b X) = e.b (m X))
    (ho₁ : Opposite A₁ B₁ a₁) (ha₁ : m a₁ = a)
    (hn : ∀ X : l₀, ∃ Y : l₁, n ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (hν₁ : ∀ h Z, ν₁ (Q₁.adjoint h Z) = ν₁ Z) (hν₁₀ : ∀ U, ν₁ (Q₁.embedding U) = 0)
    (ho : Opposite A B a)
    (C : CartanPresentation b R A a i N)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hRe : ∀ y, (ν₁ (n (C.H₀ (y,0)))).re = y ξ)
    {L : Type*} [Group L] {r₀ : L →* H}
    (hZ : ∀ y, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = C.H₀ (y,0))
    (hN : ∀ Y ∈ N, ∃ A, (1 : ℂ) ⊗ₜ[ℝ] A = Y)
    (hE : IsUnitarizableHarishChandraModule Q₁ r₀ τ d₁)
    (htemp : ∀ ρM, IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM →
      HasTemperedExponents P₀ R ρM (fun y ↦ d₁ (n (C.H₀ (y,0)))) ((d₁.comp n) '' N))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (P₀.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (hθ : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    {σ₀ : g →ₗ⋆[ℂ] g} (hσ₀ : Function.Involutive σ₀) (hb : ∀ X Y, σ₀ ⁅X,Y⁆ = ⁅σ₀ X,σ₀ Y⁆)
    (had : ∀ x k, σ₀ (P.adjoint (m₀.a k)⁻¹ (e.b (C.H₀ (x,0)))) =
      P.adjoint (m₀.a k)⁻¹ (e.b (C.H₀ (x,0))))
    (hreal : ∀ j, σ₀ (P.embedding (Z j)) = P.embedding (Z j))
    (hL : Set.range (e.i.comp r₀) =
      {k | k ∈ Set.range m₀.a ∧ P.adjoint k (e.b a) = e.b a}) :
    let I := induction A₁.r ν₁ τ d₁ P₁ e₁.i A₁.j
    let O := induction B₁.r ν₁ τ d₁ P₁ e₁.i B₁.j
    let o : Ω₀ := 1 ⊗ₜ[ℝ] (⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ : leviSpace P₀ R)
    ∃ s t : RelativeChamber P₀ R ξ, s.val = ∅ ∧ t.val = Finset.univ ∧
      ∃ (G : RelativeChamber P₀ R ξ → LieSubalgebra ℂ g) (A' : ∀ i, Splitting e (G i)),
        (∀ i : RelativeChamber P₀ R ξ, ∀ v, (∀ r : ↥(relativeWalls P₀ R ξ), r.val v ≠ 0) →
          (∀ r : ↥(relativeWalls P₀ R ξ), r ∈ i.val ↔ r.val v < 0) →
          (A' i).IsGradedBy (C.inducingDirection v)) ∧
        ∃ (G₁ : RelativeChamber P₀ R ξ → LieSubalgebra ℂ g₁) (B' : ∀ i, Splitting e₁ (G₁ i))
          (_ : ∀ i, ParabolicProjection r m (B' i) (A' i)),
          (∀ i z, (A' i).IsGradedBy (m z) → (B' i).IsGradedBy z) ∧
          ∃ (μ : Ω₀ → LieCharacter ℂ (ℂ ⊗[ℝ] l₀)) (η : Ω₀ → LieCharacter ℂ (ℂ ⊗[ℝ] l₁)),
            μ o = ν₁.comp n ∧ η o = ν₁ ∧
            (∀ z Y, η z Y = ν₁ Y + μ z (m Y) - ν₁ (n (m Y))) ∧
            ∃ (σ : RelativeChamber P₀ R ξ → Ω₀ → g →ₗ⁅ℂ⁆ Module.End ℂ V₀)
              (_f : ∀ i, IsCompactFamily (ρ := ρ₀) (i := e.i) P (A' i).j (A' i).r
                μ (fun _ ↦ d₁.comp n) (σ i) ev₀)
              (π : RelativeChamber P₀ R ξ → Ω₀ → g₁ →ₗ⁅ℂ⁆ Module.End ℂ V₀)
              (q : RelativeChamber P₀ R ξ → IntertwiningMap ((ρ₀).comp e₁.i) τ)
              (_h : ∀ i, IsCompactFamily P₁ (B' i).j (B' i).r η (fun _ ↦ d₁) (π i) (q i))
              (α : (joint ρ₀ (π s o)).Equiv I.obj.ρ)
              (β : (joint ρ₀ (π t o)).Equiv O.obj.ρ),
              (∀ i v, q i v = ev₀ v) ∧
              (∀ v, compact_evaluation P₁ e₁.i A₁.j A₁.r ν₁ τ d₁ (α v) = ev₀ v) ∧
              (∀ v, compact_evaluation P₁ e₁.i B₁.j B₁.r ν₁ τ d₁ (β v) = ev₀ v) ∧
              harishChandra P₁ I ∧ harishChandra P₁ O ∧
              (∀ i, harishChandra P₁ (induction (B' i).r ν₁ τ d₁ P₁ e₁.i (B' i).j)) ∧
              (∃ T : IntertwiningMap I.obj.ρ O.obj.ρ, T ≠ 0) ∧
              ∀ T : IntertwiningMap I.obj.ρ O.obj.ρ, T ≠ 0 →
                IsGreatest {V : Subrepresentation I.obj.ρ | V ≠ ⊤} (T.ker _ _) ∧
                IsLeast {V : Subrepresentation O.obj.ρ | V ≠ ⊥} (T.range _ _) ∧
                T.ker _ _ = I.radical ∧ T.range _ _ = O.socle ∧
                (T.range _ _).toRepresentation.IsIrreducible ∧
                (∀ V : IntertwiningMap I.obj.ρ O.obj.ρ, ∃! c : ℂ, V = c • T) ∧
                ((s = t → ∀ v, T (α v) = β v) →
                  ∃ (F : ∀ i j, Hom ρ₀ (σ i o) ρ₀ (σ j o))
                    (F₁ : ∀ i j, Hom ρ₀ (π i o) ρ₀ (π j o)),
                    IsStandardSystem ρ₀ σ (fun i ↦ i.val) o o F ∧
                    IsStandardSystem ρ₀ π (fun i ↦ i.val) o o F₁ ∧
                    transport α β 1 (F₁ s t) = T ∧
                    (∀ i j : RelativeChamber P₀ R ξ, i.val ⊆ j.val → ∀ v, F₁ i j v = F i j v) ∧
                    (∀ (i j : RelativeChamber P₀ R ξ) k, i.val ⊆ j.val → j.val \ i.val = {k} →
                      ∃ W : WallStage.{γ} (A' i) (A' j) μ (complexWall k.val),
                        W.Induces (d₁.comp n) (σ i) (σ j) ev₀ ev₀ o (F i j)) ∧
                    ∀ (n : ℕ) (u v : ℕ → P₀.weylGroup) (L : ℕ → RelativeChamber P₀ R ξ),
                      u 0 = 1 → (∀ i < n, u (i+1) = v i * u i) →
                      (inversions P₀ b (u n)).ncard =
                        ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
                      (∀ i ≤ n, IsWeylChamber P₀ R ξ b (u i) (L i)) →
                      F₁ (L 0) (L n) = string (V := fun _ ↦ V₀) (π := fun i ↦ joint ρ₀ (π i o)) F₁ L n ∧
                      (L 0 = s → L n = t → ∀ v,
                        β (string (V := fun _ ↦ V₀) (π := fun i ↦ joint ρ₀ (π i o)) F₁ L n v) = T (α v))) := by
  intro I O o
  have hrealA (u) : σ₀ (P.adjoint (m₀.a u)⁻¹ (e.b a)) = P.adjoint (m₀.a u)⁻¹ (e.b a) := by
    rw [← C.h₀]
    exact had _ u
  obtain ⟨hk,hd,hstab⟩ := m₀.levi_stabilizer ho.fixed hrealA hL
  obtain ⟨hir,hE₀,χ,hχs,eq⟩ := central_unitary_restriction hm₀ hn hE
  obtain ⟨hν,hν₀⟩ := hm₀.restrict_character ν₁ hν₁ hν₁₀
  obtain ⟨s,t,hs,ht,G,U,hg,hoU,hop,μ,hμ',_,σ,f,U₀,_,_,hU,_,hC,hwall,hker,him,hu⟩ :=
    real_standard_system (ν₁.comp n) ho hstab hν hν₀ C hξ hRe hd hZ hN hE₀ htemp
      hc m₀ hz θ hi hK hθ hσ₀ hb had hreal hk
  obtain ⟨G₁,V,hpp,hg'⟩ := lift_parabolic_family hr hm₀ hj hj' ho₁ hop
  obtain ⟨η,hη,hvar,π,q,hf',D,hq,heq,hD,hC₁,hK₁,hR₁,hu₁⟩ :=
    central_parabolic_system hr hι hj hj' hpp hop χ hχs eq ν₁ hμ' f hU hC s t hker him hu
  have hA := hg' s a₁ (by rw [ha₁];exact hoU.isGradedBy)
  have hB := hg' t (-a₁) (by rw [map_neg,ha₁];exact hoU.symm.isGradedBy)
  have h₁ := ((hf' s).change_grading hA ho₁.isGradedBy).equiv A₁.sum o
  have h₂ := ((hf' t).change_grading hB ho₁.symm.isGradedBy).equiv B₁.sum o
  rw [hη] at h₁ h₂
  obtain ⟨α,hα⟩ := h₁
  obtain ⟨β,hβ⟩ := h₂
  have hst (j : RelativeChamber P₀ R ξ) : s.val ⊆ j.val := by rw [hs];exact Finset.empty_subset _
  obtain ⟨hne,hend⟩ := hD.end_modules s t hst hK₁ hR₁ hu₁ I O α β
  refine ⟨s,t,hs,ht,G,U,hg,G₁,V,hpp,hg',μ,η,hμ',hη,hvar,σ,f,π,q,hf',α,β,hq,
    fun v ↦ (hα v).trans (hq s v),fun v ↦ (hβ v).trans (hq t v),
    GK.harish_chandra_equiv I (hC₁ s) α,GK.harish_chandra_equiv O (hC₁ t) β,
    ?_,hne,fun T hT ↦ ?_⟩
  · intro j
    have h := (hf' j).equiv (V j).sum o
    rw [hη] at h
    exact GK.harish_chandra_equiv (induction (V j).r ν₁ τ d₁ P₁ e₁.i (V j).j) (hC₁ j) h.choose
  obtain ⟨h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hend T hT
  refine ⟨h₃,h₄,h₅,h₆,h₇,h₈,fun hzero ↦ ?_⟩
  obtain ⟨F₁,hF₁,he₁⟩ := h₉ hzero
  obtain ⟨F',hF',he'⟩ := hU.match_normalization hD (fun i j _ ↦ heq i j) s hst hF₁
  refine ⟨F',F₁,hF',hF₁,he₁,he',?_,?_⟩
  · intro i j k hij he
    obtain ⟨B,_⟩ := hwall i j k hij he
    have hy := (mem_leviSpace P₀ R ξ).mpr hξ.2.1
    exact ⟨B,B.factor (α := fun k : ↥(relativeWalls P₀ R ξ) ↦ complexWall k.val) (i := k)
      (complexWall_one hy) hE₀.1.1 hE₀.1.2.1 (f i) (f j) (hC i).2.2
      (hF'.regular i j hij).2.2⟩
  exact weyl_endpoints (b := b) s t hF₁ α β T he₁

end Langlands.RealCoveringGroups.StandardIntegral
