import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JointShifts
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeJoint
import LanglandsLean.RepresentationTheory.HarishChandra.Families.PersistentWeights

/-! # Strict bounds at the special parameter for the relative affine list -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V I R W u : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {σ : ℂ → u →ₗ⁅ℂ⁆ End ℂ V} {D : Set ℂ}

/-- A sum of shifts is again nonnegative real on the chosen grading.

Blueprint: harish_chandra.relative_list
-/
theorem sum_real_shifts (α : R → I → ℂ) (x : I) (hx : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ α k x = t)
    (l : List R) : ∃ t : ℝ, 0 ≤ t ∧ (l.map α).sum x = t := by
  induction l with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons k l ih =>
    obtain ⟨a,ha,ea⟩ := hx k
    obtain ⟨b,hb,eb⟩ := ih
    exact ⟨a+b,add_nonneg ha hb,by
      rw [List.map_cons,List.sum_cons,Pi.add_apply,ea,eb,Complex.ofReal_add]⟩

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unique possible equality case is excluded by its relative slope.

Blueprint: harish_chandra.relative_list
-/
theorem relative_list [Countable W] [Countable R]
    (U : Submodule ℂ V) (A : ℂ → I → End ℂ V) (T : ℂ → R → End ℂ V)
    (α : R → I → ℂ) (x : I) (χ : ℂ) (η : I → ℂ)
    (hD : ¬D.Countable) (hg : ∀ z ∈ D, IsFinitelyGeneratedLieAction (σ z))
    (hc : ∀ z ∈ D, ∀ i j v, A z i (A z j v) = A z j (A z i v))
    (ha : ∀ z ∈ D, ∀ y X, ∃ Y, ∀ v, A z y (σ z X v) - σ z X (A z y v) = σ z Y v)
    (hu : ∀ z ∈ D, ∀ X, U ≤ U.comap (σ z X)) (hs : ∀ z ∈ D, ∀ y, U ≤ U.comap (A z y))
    (hα : ∀ z ∈ D, ∀ k y v,
      A z y (T z k v) - T z k (A z y v) = α k y • T z k v)
    (hT : ∀ z ∈ D, Submodule.span ℂ (Set.range (σ z)) = Submodule.span ℂ (Set.range (T z)))
    (hx : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ α k x = t)
    (r b : W → I → ℂ)
    (ho : ∀ z ∈ D, ∀ (μ : I → ℂ) (f : Dual ℂ V), f ≠ 0 →
      (∀ X v, f (σ z X v) = 0) → (∀ y v, f (A z y v) = μ y • f v) →
      ∃ w, (∀ y, μ y = r w y + z * b w y) ∧
        (χ.re < (r w x).re ∨ r w x = χ ∧ b w = η))
    (hl : ∀ c : I → ℂ, c x = χ → {z ∈ D | ∃ f : Dual ℂ V,
      (∃ v ∈ U, f v ≠ 0) ∧ (∀ X, ∀ v ∈ U, f (σ z X v) = 0) ∧
      ∀ y, ∀ v ∈ U, f (A z y v) = (c y + z * η y) • f v}.Countable) :
    ∃ D' ⊆ D, ¬D'.Countable ∧ ∀ z ∈ D', ∀ (μ : ℂ) (f : Dual ℂ V),
      (∃ v ∈ U, f v ≠ 0) → (∀ X, ∀ v ∈ U, f (σ z X v) = 0) →
      (∀ v ∈ U, f (A z x v) = μ • f v) → ∃ (w : W) (l : List R),
      χ.re < (r w x + (l.map α).sum x).re ∧ μ = r w x + (l.map α).sum x + z * b w x := by
  let C := fun p : W × List R ↦ r p.1 + (p.2.map α).sum
  let F := fun z (p : W × List R) ↦ ∃ f : Dual ℂ V, (∃ v ∈ U, f v ≠ 0) ∧
    (∀ X, ∀ v ∈ U, f (σ z X v) = 0) ∧
    ∀ y, ∀ v ∈ U, f (A z y v) = (C p y + z * η y) • f v
  obtain ⟨D',hd,hD',hF⟩ := uncountable_occurrences hD F
  refine ⟨D',hd,hD',fun z hz μ f hn hf he ↦ ?_⟩
  have h := hd hz
  obtain ⟨a,g,ha',hn',hg',he'⟩ := relative_joint (hg z h) (A z) (hc z h) (ha z h)
    U (hu z h) (hs z h) x μ f hn hf he
  obtain ⟨l,k,hk,hk',hμ⟩ := ordinary_of_relative_joint (A z) (T z) α (hα z h)
    (hT z h) (hg z h) (hc z h) U (hu z h) (hs z h) a g hn' hg' he'
  obtain ⟨w,hw,hw'⟩ := ho z h (fun y ↦ a y - (l.map α).sum y) k hk hk' hμ
  have e (y) : a y = r w y + (l.map α).sum y + z * b w y :=
    (sub_eq_iff_eq_add.mp (hw y)).trans (add_right_comm _ _ _)
  refine ⟨w,l,?_,ha'.symm.trans (e x)⟩
  obtain ⟨t,ht,et⟩ := sum_real_shifts α x hx l
  rw [et,Complex.add_re,Complex.ofReal_re]
  rcases hw' with hlt | ⟨hr,hb⟩
  · exact lt_of_lt_of_le hlt (le_add_of_nonneg_right ht)
  rw [hr]
  rcases ht.eq_or_lt with ht | ht
  · have hec : C (w,l) x = χ := by
      change r w x + (l.map α).sum x = χ
      rw [et,← ht,Complex.ofReal_zero,add_zero,hr]
    have hfp : F z (w,l) := by
      refine ⟨g,hn',hg',fun y v hv ↦ ?_⟩
      rw [he' y v hv,e,hb]
      rfl
    exact (hF z hz (w,l) hfp (hl _ hec)).elim
  exact lt_add_of_pos_right _ ht

end Langlands.HarishChandra.Jacquet
