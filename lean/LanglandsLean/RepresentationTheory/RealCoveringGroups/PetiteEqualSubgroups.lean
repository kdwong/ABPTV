import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteChartComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylClassSets

/-! Transport across equal Cartan and compact subgroups with different charts. -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _))
local notation "W[" A "," K "]" => ↥(N[A,K]) ⧸ Subgroup.subgroupOf A (N[A,K])
local notation "i[" A "," K "]" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)

/-- Equal ambient Cartan and compact subgroups have canonically isomorphic
normalizer quotients. -/
def compactWeylEquivOfSubgroupEq
    {G : Type*} [Group G] {A K A' K' : Subgroup G}
    (hA : A = A') (hK : K = K') : W[A,K] ≃* W[A',K'] := by
  subst A' K'
  exact MulEquiv.refl _

/-- The isomorphism for equal ambient subgroups sends the class of a
normalizer representative to the class of the same ambient element. -/
theorem compactWeylEquivOfSubgroupEq_mk
    {G : Type*} [Group G] {A K A' K' : Subgroup G}
    (hA : A = A') (hK : K = K')
    (x : ↥(N[A,K])) (y : ↥(N[A',K'])) (hxy : (x : G) = (y : G)) :
    compactWeylEquivOfSubgroupEq hA hK (QuotientGroup.mk x) = QuotientGroup.mk y := by
  subst A' K'
  rw [Subtype.ext hxy]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The equality of Weyl classes is preserved when the ambient Cartan and
compact subgroups coincide, the compact charts are smoothly equivalent,
and the inducing extensions are isomorphic. -/
theorem petiteWeylConstituents_eq_of_equal_subgroups
    {G E E' H H' J F F' : Type*} [Group G] [TopologicalSpace G]
    {A K A' K' : Subgroup G} (hA : A = A') (hK : K = K')
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [ChartedSpace H K] [ChartedSpace H' K'] [LieGroup I ∞ K] [LieGroup I' ∞ K']
    [CompactSpace K] [CompactSpace K']
    [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
    (γ : J → ℝ → K) (γ' : J → ℝ → K')
    (h₀ : ∀ α, γ α 0 = 1) (h₀' : ∀ α, γ' α 0 = 1)
    (hγ : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ α))
    (hγ' : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (γ' α))
    (hs : ContMDiff I I' ∞ (MulEquiv.subgroupCongr hK))
    (hs' : ContMDiff I' I ∞ (MulEquiv.subgroupCongr hK).symm)
    (hr : ∀ α t, MulEquiv.subgroupCongr hK (γ α t) = γ' α t)
    {δ : Representation ℂ ↥(A ⊓ K) F}
    {μ₀ : Representation ℂ K F} (hδ : μ₀.comp i[A,K] = δ)
    (τ₀ : Representation ℂ K' F')
    (e : Representation.Equiv μ₀ (τ₀.comp (MulEquiv.subgroupCongr hK).toMonoidHom))
    {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (w : W[A',K'] ≃* P.weylGroup)
    (h : petiteWeylConstituents A' K' (fun α ↦ rootCompactGenerator (I := I') (γ' α) (h₀' α))
        (τ₀.comp i[A',K']) (show τ₀.comp i[A',K'] = _ from rfl) =
      petiteIrreducibleWeylTypes A' K' P b w) :
    petiteWeylConstituents A K (fun α ↦ rootCompactGenerator (I := I) (γ α) (h₀ α)) δ hδ =
      petiteIrreducibleWeylTypes A K P b ((compactWeylEquivOfSubgroupEq hA hK).trans w) := by
  subst A' K'
  have hr' : γ = γ' := funext fun α ↦ funext fun t ↦ hr α t
  subst γ'
  let Z := fun α ↦ rootCompactGenerator (I := I) (γ α) (h₀ α)
  let Z' := fun α ↦ rootCompactGenerator (I := I') (γ α) (h₀ α)
  let δ' := τ₀.comp i[A,K]
  have e' : μ₀.Equiv τ₀ := e
  have h₁ := petiteWeylConstituents_eq_of_inducing_equiv A K Z hδ
    (show τ₀.comp i[A,K] = δ' from rfl) e'
  have h₂ := petiteWeylConstituents_eq_of_smooth_identity (I := I) (I' := I')
    A K δ' (show τ₀.comp i[A,K] = δ' from rfl) hs hs' γ h₀ hγ hγ'
  exact h₁.trans (h₂.trans h)

end Langlands.RealCoveringGroups
