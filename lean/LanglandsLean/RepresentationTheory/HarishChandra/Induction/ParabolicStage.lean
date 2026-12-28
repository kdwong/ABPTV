import LanglandsLean.RepresentationTheory.HarishChandra.Induction.FamilyStages
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PreimageRadicals

/-! # Induction from a parabolic inverse image -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {Ω K H C g p q b l m : Type*} [Group K] [Group H] [Group C]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing b] [LieAlgebra ℂ b] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {e : PairEmbedding Q P} {e' : PairEmbedding M Q}
  {U : Splitting e₀ p} {A : Splitting e q} {B : Splitting e' b}
  {η : Ω → LieCharacter ℂ l} {ν μ : Ω → LieCharacter ℂ m}

/-- The direct parabolic is the inverse image of the inner one
and the two inducing characters add after pullback.

Blueprint: harish_chandra.parabolic_stage
-/
def IsParabolicStage (U : Splitting e₀ p) (A : Splitting e q) (B : Splitting e' b)
    (μ : Ω → LieCharacter ℂ m) (η : Ω → LieCharacter ℂ l) (ν : Ω → LieCharacter ℂ m) : Prop :=
  e₀.i = e.i.comp e'.i ∧
    (∃ (c : p →ₗ⁅ℂ⁆ q) (s : p →ₗ⁅ℂ⁆ b), U.j = A.j.comp c ∧ U.r = B.r.comp s ∧
      (∀ X, A.r (c X) = B.j (s X)) ∧
      ∀ Y, A.r Y ∈ Set.range B.j → Y ∈ Set.range c) ∧
    ∀ z Y, μ z (B.r Y) = η z (B.j Y) + ν z (B.r Y)

variable {E V W : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {τ : Representation ℂ C E} {d : Ω → m →ₗ⁅ℂ⁆ Module.End ℂ E}
  {ρ : Representation ℂ H V} {κ : Representation ℂ K W}
  {δ : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ V} {γ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ W}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1650000 in
/-- The compact outer evaluation exists with its prescribed inner
and direct evaluations. It is independent of the parameter.

Blueprint: harish_chandra.parabolic_stage
-/
theorem IsParabolicStage.compact (h : IsParabolicStage U A B μ η ν)
    {u : IntertwiningMap (ρ.comp e'.i) τ} {t : IntertwiningMap (κ.comp e₀.i) τ}
    (h₀ : IsCompactFamily P U.j U.r μ d γ t) (h₂ : IsCompactFamily Q B.j B.r ν d δ u)
    (hη : ∀ z h Y, η z (Q.adjoint h Y) = η z Y)
    (hη₀ : ∀ z X, η z (Q.embedding X) = 0) (x : Ω) :
    ∃ v : IntertwiningMap (κ.comp e.i) ρ,
      IsCompactFamily P A.j A.r η δ γ v ∧ ∀ w, u (v w) = t w := by
  obtain ⟨hi,⟨c,s,hj,hr,he,hp⟩,hμ⟩ := h
  have hc : Function.Injective c := by
    intro X Y h
    apply U.injective
    rw [hj,LieHom.comp_apply,LieHom.comp_apply,h]
  obtain ⟨a,ha,hs⟩ := preimage_radicals c s A.r B.r B.j A.t hc B.injective A.rt he hp
  have := P.finite
  have : Module.Finite ℂ p := Module.Finite.of_injective U.j.toLinearMap U.injective
  have : Module.Finite ℂ (B.r.comp s).ker := by infer_instance
  have hg := U.sum
  rw [hj] at hg
  obtain ⟨σ,h₁⟩ := A.exists_compact_family η δ h₂.compatible hη hη₀
  have hd : ∃ t' : IntertwiningMap (κ.comp (e.i.comp e'.i)) τ,
      IsCompactFamily P (A.j.comp c) (B.r.comp s) μ d γ t' ∧ ∀ w, t' w = t w := by
    rw [← hi,← hj,← hr]
    exact ⟨t,h₀,fun _ ↦ rfl⟩
  obtain ⟨t',h₀',ht⟩ := hd
  obtain ⟨v,hv,hu⟩ := h₀'.stages h₁ h₂ x hc a ha hs he
    (fun z X ↦ by rw [he]; exact hμ z (s X)) hg (regular_restriction e.i e.pull e.point)
  exact ⟨v,hv,fun w ↦ (hu w).trans (ht w)⟩

end Langlands.HarishChandra.Parabolic
