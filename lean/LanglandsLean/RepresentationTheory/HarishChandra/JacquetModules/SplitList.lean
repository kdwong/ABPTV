import LanglandsLean.RepresentationTheory.HarishChandra.Families.CartanFamily
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RefinedOrdinary
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompactSlope
import LanglandsLean.RepresentationTheory.HarishChandra.Families.PersistentWeights

/-! # The finite list of ordinary split weights -/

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
set_option maxHeartbeats 1800000 in
/-- After removing a countable set, each simultaneous ordinary weight
belongs to a fixed finite affine list and occurs along its line uncountably often.

Blueprint: harish_chandra.split_list
-/
theorem IsCartanRefinement.split_list
    (h : ∀ z, IsGKModule P ρ (σ z)) {S : Set V}
    (hs : S.Countable) (hspan : Submodule.span ℂ S = ⊤)
    (hD : ¬D.Countable) (hg : ∀ z ∈ D, IsFinitelyGeneratedLieAction ((σ z).comp i))
    (hc : ∀ z ∈ D, ∀ u : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ s),
      ∃ c : ℂ, ∀ v, UniversalEnvelopingAlgebra.lift ℂ ((σ z).comp j) u.val v = c • v)
    (ψ ζ : Dual ℂ t) (he : ∀ z ∈ D, ∃ g : Dual ℂ V, g ≠ 0 ∧
      (∀ X : positiveRootSubalgebra t H, ∀ v, g (σ z (j X) v) = 0) ∧
      ∀ X : t, ∀ v, g (σ z (j X) v) = (ψ X + z * ζ X) • g v) :
    ∃ r : (R₀).weylGroup → I → ℂ, ∃ D' ⊆ D, ¬D'.Countable ∧
      ∀ z ∈ D', ∀ (μ : I → ℂ) (f : Dual ℂ V), f ≠ 0 →
      (∀ Y v, f (σ z (i Y) v) = 0) → (∀ y v, f (σ z (j (B y)) v) = μ y • f v) →
      ∃ w : (R₀).weylGroup,
        let b := RootPairing.Equiv.weightEquiv R₀ R₀ w.1 ζ
        (∀ y, μ y = r w y + z * b (B y)) ∧
        (∀ (X : t) (Z : P.group.Lie), j X = P.embedding Z → b X = 0) ∧
        ¬{x ∈ D | ∃ a : Dual ℂ V, a ≠ 0 ∧ (∀ Y v, a (σ x (i Y) v) = 0) ∧
          ∀ y v, a (σ x (j (B y)) v) = (r w y + x * b (B y)) • a v}.Countable := by
  obtain ⟨r,hr'⟩ := cartan_family t H hr.regular (fun z ↦ (σ z).comp j) hc ψ ζ he
  let b (w : (R₀).weylGroup) := RootPairing.Equiv.weightEquiv R₀ R₀ w.1 ζ
  let A (z : ℂ) (w : (R₀).weylGroup) := ∃ f : Dual ℂ V, f ≠ 0 ∧
    (∀ Y v, f (σ z (i Y) v) = 0) ∧
    ∀ X : t, ∀ v, f (σ z (j X) v) = (r w X + z * b w X) • f v
  have := RootPairing.finite_weylGroup R₀
  obtain ⟨D',hd,hD',ho⟩ := uncountable_occurrences hD A
  refine ⟨fun w y ↦ r w (B y),D',hd,hD',fun z hz μ f hf hu hμ ↦ ?_⟩
  obtain ⟨g,χ,hg',_,hn,hχ,hμ'⟩ := hr.refine_ordinary id μ (σ z) (hg z (hd hz)) ⊥
    (fun _ ↦ bot_le) (fun _ ↦ bot_le) f hf (by simp) hu hμ
  obtain ⟨w,hw⟩ := hr' z (hd hz) χ g hg' hn hχ
  have hA : A z w := by
    refine ⟨g,hg',fun Y v ↦ ?_,fun X v ↦ (hχ X v).trans (congrArg (· • g v) (hw X))⟩
    obtain ⟨X,hX⟩ := hr.positive Y
    rw [← hX,hn]
  have hw' := ho z hz w hA
  refine ⟨w,fun y ↦ (hμ' y).symm.trans (hw _),?_,?_⟩
  · intro X Z hZ
    choose a ha _hu he' using (fun z : {z ∈ D | A z w} ↦ z.property.2)
    exact compact_slope h hs hspan hw' a ha Z (r w X) (b w X)
      (fun z v ↦ by rw [← hZ]; exact he' z X v)
  · intro hc'
    apply hw'
    apply hc'.mono
    rintro x ⟨hx,a,ha,hu',hχ'⟩
    exact ⟨hx,a,ha,hu',fun y ↦ hχ' (B y)⟩

end Langlands.HarishChandra.Jacquet
