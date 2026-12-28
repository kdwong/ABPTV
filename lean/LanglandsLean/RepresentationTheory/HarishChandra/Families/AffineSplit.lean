import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SplitList

/-! # Slopes of ordinary split weights on an uncountable set -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra LieModule

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s g u I : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]
  {H : t} {i : u →ₗ⁅ℂ⁆ g} {B : I → t}

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (hr : IsCartanRefinement j t H i B)

variable {K : Type*} [Group K] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
  {D : Set ℂ}

local notation "R₀" => IsKilling.rootSystem t

include hr in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- Select a single affine weight for any specified property occurring
on uncountably many ordinary split eigenforms.

Blueprint: harish_chandra.affine_split
-/
theorem IsCartanRefinement.affine_split
    (h : ∀ z, IsGKModule P ρ (σ z)) {S : Set V}
    (hs : S.Countable) (hspan : Submodule.span ℂ S = ⊤)
    (hD : ¬D.Countable) (hg : ∀ z ∈ D, IsFinitelyGeneratedLieAction ((σ z).comp i))
    (hc : ∀ z ∈ D, ∀ u : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
      ∃ c : ℂ, ∀ v, UniversalEnvelopingAlgebra.lift ℂ ((σ z).comp j) u.val v = c • v)
    (ψ ζ : Dual ℂ t) (he : ∀ z ∈ D, ∃ g : Dual ℂ V, g ≠ 0 ∧
      (∀ X : positiveRootSubalgebra t H, ∀ v, g (σ z (j X) v) = 0) ∧
      ∀ X : t, ∀ v, g (σ z (j X) v) = (ψ X + z * ζ X) • g v)
    (R : ℂ → (I → ℂ) → Prop)
    (hf : ∀ z ∈ D, ∃ (μ : I → ℂ) (f : Dual ℂ V), R z μ ∧ f ≠ 0 ∧
      (∀ Y v, f (σ z (i Y) v) = 0) ∧ ∀ y v, f (σ z (j (B y)) v) = μ y • f v) :
    ∃ (w : (R₀).weylGroup) (c : I → ℂ),
      let b := RootPairing.Equiv.weightEquiv R₀ R₀ w.1 ζ
      (∀ (X : t) (Z : P.group.Lie), j X = P.embedding Z → b X = 0) ∧
      ¬{z ∈ D | R z (fun y ↦ c y + z * b (B y))}.Countable := by
  obtain ⟨r,D',hd,hD',hl⟩ := hr.split_list h hs hspan hD hg hc ψ ζ he
  let b (w : (R₀).weylGroup) := RootPairing.Equiv.weightEquiv R₀ R₀ w.1 ζ
  let A (z : ℂ) (w : (R₀).weylGroup) :=
    (∀ (X : t) (Z : P.group.Lie), j X = P.embedding Z → b w X = 0) ∧
    R z (fun y ↦ r w y + z * b w (B y))
  have ha (z) (hz : z ∈ D') : ∃ w, A z w := by
    obtain ⟨μ,f,hR,hf',hu,hμ⟩ := hf z (hd hz)
    obtain ⟨w,hw,hb,_⟩ := hl z hz μ f hf' hu hμ
    exact ⟨w,hb,show R z (fun y ↦ r w y + z * b w (B y)) from (funext hw) ▸ hR⟩
  have := RootPairing.finite_weylGroup R₀
  obtain ⟨w,hw⟩ := uncountable_choice hD' A ha
  have hn : {z ∈ D' | A z w}.Infinite := fun h ↦ hw h.countable
  obtain ⟨z,hz⟩ := hn.nonempty
  refine ⟨w,r w,hz.2.1,?_⟩
  intro h'
  apply hw
  apply h'.mono
  exact fun x hx ↦ ⟨hd hx.1,hx.2.2⟩

end Langlands.HarishChandra.Jacquet
