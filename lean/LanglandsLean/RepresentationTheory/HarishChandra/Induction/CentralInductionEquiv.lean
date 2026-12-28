import LanglandsLean.RepresentationTheory.HarishChandra.Families.CentralFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.Families.CanonicalCompactFamily

/-! # Enlarging the central algebra in normalized parabolic induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p p₁ l l₁ g g₁ : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing p₁] [LieAlgebra ℂ p₁]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l₁] [LieAlgebra ℂ l₁]
  [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H l₁} {e₁ : PairEmbedding Q₁ P₁}
  {A : Splitting e p} {B : Splitting e₁ p₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {s : l₁ →ₗ⁅ℂ⁆ l}

attribute [local instance] PairInduction.additive CompactInduction.additive

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {τ : Representation ℂ H E}
  {d : l →ₗ⁅ℂ⁆ End ℂ E} {d₁ : l₁ →ₗ⁅ℂ⁆ End ℂ E}
  {ν : LieCharacter ℂ l} {ν₁ : LieCharacter ℂ l₁}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "I" => (induction A.r ν τ d P e.i A.j)
local notation "I₁" => (induction B.r ν₁ τ d₁ P₁ e₁.i B.j)

private theorem actions {X : GK P} (hx : harishChandra P X) :
    IsHarishChandraModule P X.compact X.differential := by
  obtain ⟨ρ,σ,h,he⟩ := hx
  have hρ : X.compact = ρ := by
    ext k v
    exact DFunLike.congr_fun (DFunLike.congr_fun he (FreeMonoid.of (.inl k))) v
  have hσ : X.differential = σ := by
    ext Y v
    exact DFunLike.congr_fun (DFunLike.congr_fun he (FreeMonoid.of (.inr Y))) v
  rw [hρ,hσ]
  exact h

set_option maxHeartbeats 3800000 in
/-- The canonical algebraic inductions before and after adjoining the common
central character are identified by equality of evaluation at the identity.

Blueprint: harish_chandra.central_induction_equiv
-/
theorem ParabolicProjection.induction_equiv
    [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
    [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
    (L : ParabolicProjection r s B A)
    (hr : IsPairProjection P₁ P r) (hi : e₁.i = e.i)
    (hτ : IsGKModule Q τ d) (hν : ∀ k Y, ν (Q.adjoint k Y) = ν Y)
    (hν₀ : ∀ Z, ν (Q.embedding Z) = 0)
    (χ : LieCharacter ℂ l₁) (hd : d₁ = centralAction s χ d)
    (c : LieCharacter ℂ g₁) (hc : ∀ k X, c (P₁.adjoint k X) = c X)
    (h₀ : ∀ Y, c (P₁.embedding Y) = 0)
    (ht : ∀ Y, c (B.j Y) = χ (B.r Y) + ν₁ (B.r Y) - ν (s (B.r Y)))
    (hI : harishChandra P I) :
    harishChandra P₁ I₁ ∧
    ∃ α : Representation.Equiv (joint (I).compact (centralAction r c (I).differential)) (I₁).obj.ρ,
      ∀ v, compact_evaluation P₁ e₁.i B.j B.r ν₁ τ d₁ (α v) =
        compact_evaluation P e.i A.j A.r ν τ d v := by
  have hv := A.canonical_family hτ hν hν₀
  obtain ⟨q,hq,h₁⟩ := hv.central hr hi L χ (fun _ ↦ ν₁) (fun _ ↦ c)
    (fun _ ↦ hc) (fun _ ↦ h₀) (fun _ ↦ ht)
  rw [← hd] at h₁
  obtain ⟨α,hα⟩ := h₁.equiv B.sum ()
  have ha := actions hI
  have hC : IsHarishChandraModule P₁ (I).compact (centralAction r c (I).differential) := by
    refine ⟨h₁.compatible (),?_,(central_generation_iff hr.onto c _).mpr ha.2.2⟩
    rw [hr.group]
    exact ha.2.1
  exact ⟨GK.harish_chandra_equiv I₁ hC α,α,fun v ↦ (hα v).trans (hq v)⟩

end Langlands.HarishChandra.Parabolic
