import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryWeight
import LanglandsLean.RepresentationTheory.HarishChandra.Families.EvaluationCartan
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.DerivedCentre
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SplitList
import LanglandsLean.RepresentationTheory.HarishChandra.Families.GradingLine

/-! # Ordinary weights of the induced family on the grading line -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  (P : HarishChandraPair K g)
  (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

variable {P σ} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : ℂ → LieCharacter ℂ l} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) σ q)


open Jacquet

variable {J : Set l} (hJ : ∀ Y ∈ J, ∃ (Z : l) (c : ℂ), c ≠ 0 ∧ ⁅Z,Y⁆ = c • Y)
  {a : l} {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g}
  (hi : Submodule.span ℂ (Set.range i) =
    Submodule.span ℂ (A.positiveDirections a ∪ e.b '' J))

variable {s I : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]
  {Δ : t} {Z : I → t}
  (hr : IsCartanRefinement j t Δ i Z)
  (ht : ∀ X : t, ∃ Y, A.j Y = j X)
  (hn : ∀ X : positiveRootSubalgebra t Δ, ∃ Y, A.j Y = j X)
  {p' : Type*} [LieRing p'] [LieAlgebra ℂ p'] {B : Splitting e p'}
  [HasCentralRadical ℂ g] (L : IsGradingLine e a ν) (ho : Opposite A B a)
  (hτ : IsGKModule Q τ d) [(joint τ d).IsIrreducible] (ha : Q.group.FiniteMultiplicities τ)
  (hM : power (d '' J) 1 ≠ ⊤)
  (hg : ∀ z, IsFinitelyGeneratedLieAction ((σ z).comp i))
  (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
  (hK : ∀ k, ∃ a : s →ₗ⁅ℂ⁆ s, (∀ X, P.adjoint k (j X) = j (a X)) ∧
      ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp a) z.val = z.val)

set_option quotPrecheck false
local notation "R₀" => IsKilling.rootSystem t
local notation "ζ₀" => ((killingForm ℂ g (e.b a)).comp (j.comp t.incl).toLinearMap)

include h hJ hi hr ht hn L ho hτ ha hM hg hj hK

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2450000 in
/-- A uniform affine list, with compact slope zero and each retained
weight occurring at uncountably many complex parameters, after restricting
to any prescribed uncountable set.

Blueprint: harish_chandra.induced_weights
-/
theorem IsCompactFamily.induced_weights_on {D₀ : Set ℂ} (hD₀ : ¬D₀.Countable) :
    ∃ r : (R₀).weylGroup → I → ℂ, ∃ D ⊆ D₀, ¬D.Countable ∧ 0 ∉ D ∧
      ∀ z ∈ D, ∀ μ : I → ℂ, IsOrdinaryWeight (σ z) i (fun y ↦ j (Z y)) μ →
      ∃ w : (R₀).weylGroup,
        let b := RootPairing.Equiv.weightEquiv R₀ R₀ w.1 ζ₀
        (∀ y, μ y = r w y + z * b (Z y)) ∧
        (∀ (X : t) (Y : P.group.Lie), j X = P.embedding Y → b X = 0) ∧
        ¬{u : ℂ | IsOrdinaryWeight (σ u) i (fun y ↦ j (Z y))
          (fun y ↦ r w y + u * b (Z y))}.Countable := by
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨x,hx,he⟩ := section_at_identity e.i hτ.1 e.pull e.point e.closed Q.reductive y
    obtain ⟨v,hv⟩ := h.full x hx
    exact ⟨v,by simpa only [map_one,Module.End.one_apply] using (hv 1).trans he⟩
  have hp := ho.parameter (lie_self _) L.slope
  obtain ⟨ψ,f,hf,_,he⟩ := h.evaluation_cartan L.affine hp hJ hi hr ht hn hs hM (hg 0)
  have hG := IsCompactFamily.generic_chamber L ho h ho hτ ha
  let D := D₀ \ ({z | ¬(joint ρ (σ z)).IsIrreducible} ∪ {0})
  have hD : ¬D.Countable := by
    intro hD
    have h₀ := hG.union (Set.countable_singleton 0)
    apply hD₀
    apply (h₀.union hD).mono
    exact fun z hz ↦ or_iff_not_imp_left.mpr fun he ↦ ⟨hz,he⟩
  have had := admissible_of_evaluation (L := P.group) e.i (regular_restriction e.i e.pull e.point)
    Q.reductive ha q.toLinearMap (q.isIntertwining _ _) h.separates
  obtain ⟨S,hS,hspan⟩ := h.countable hτ 0
  have hc (z : ℂ) (hz : z ∈ D) : ∀ w : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
      ∃ c : ℂ, ∀ v, UniversalEnvelopingAlgebra.lift ℂ ((σ z).comp j) w.val v = c • v := by
    have : (joint ρ (σ z)).IsIrreducible := Classical.byContradiction (fun hn ↦ hz.2 (Or.inl hn))
    exact derived_centre j hj hK (h.compatible z) had
  obtain ⟨r,U,hd,hu,hw⟩ := hr.split_list h.compatible hS hspan hD (fun z _ ↦ hg z)
    hc ψ ζ₀ (fun z _ ↦ ⟨f,hf,he z⟩)
  refine ⟨r,U,hd.trans Set.sdiff_subset,hu,fun hz ↦ (hd hz).2 (Or.inr rfl),?_⟩
  rintro z hz μ ⟨a,ha,ha',hμ⟩
  obtain ⟨w,hw',hb,hc'⟩ := hw z hz μ a ha ha' hμ
  refine ⟨w,hw',hb,fun he' ↦ hc' ?_⟩
  apply he'.mono
  exact fun _ hx ↦ hx.2

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2450000 in
/-- A uniform affine list, with compact slope zero and each retained
weight occurring at uncountably many complex parameters.

Blueprint: harish_chandra.induced_weights
-/
theorem IsCompactFamily.induced_weights :
    ∃ r : (R₀).weylGroup → I → ℂ, ∃ D : Set ℂ, ¬D.Countable ∧ 0 ∉ D ∧
      ∀ z ∈ D, ∀ μ : I → ℂ, IsOrdinaryWeight (σ z) i (fun y ↦ j (Z y)) μ →
      ∃ w : (R₀).weylGroup,
        let b := RootPairing.Equiv.weightEquiv R₀ R₀ w.1 ζ₀
        (∀ y, μ y = r w y + z * b (Z y)) ∧
        (∀ (X : t) (Y : P.group.Lie), j X = P.embedding Y → b X = 0) ∧
        ¬{u : ℂ | IsOrdinaryWeight (σ u) i (fun y ↦ j (Z y))
          (fun y ↦ r w y + u * b (Z y))}.Countable := by
  obtain ⟨r,U,_,hu,h₀,hw⟩ :=
    h.induced_weights_on hJ hi hr ht hn L ho hτ ha hM hg hj hK not_countable_complex
  exact ⟨r,U,hu,h₀,hw⟩

end Langlands.HarishChandra.Parabolic
