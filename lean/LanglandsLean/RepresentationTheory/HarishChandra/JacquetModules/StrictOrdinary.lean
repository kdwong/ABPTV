import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryWeight
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanRefinement
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.PositiveTests
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeList

/-! # Strict relative ordinary exponents for a Cartan refinement -/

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

variable {D : Set ℂ} {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}
  [Module.Finite ℂ u] [LieModule.IsNilpotent u u]

include hr in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A countable list of scalar affine exponents with strict constant terms.

Blueprint: harish_chandra.strict_ordinary
-/
theorem IsCartanRefinement.strict_ordinary
    (U : Submodule ℂ V) (x : I) (χ : ℂ) (η : I → ℂ)
    (hD : ¬D.Countable) (hg : ∀ z ∈ D, IsFinitelyGeneratedLieAction ((σ z).comp i))
    (hu : ∀ z ∈ D, ∀ X, U ≤ U.comap (σ z (i X)))
    (hs : ∀ z ∈ D, ∀ y, U ≤ U.comap (σ z (j (B y))))
    {R : Type*} [Countable R] (T : R → g) (α : R → I → ℂ)
    (hT : Submodule.span ℂ (Set.range i) = Submodule.span ℂ (Set.range T))
    (hα : ∀ k y, ⁅j (B y),T k⁆ = α k y • T k)
    (hx : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ α k x = t)
    {W : Type*} [Countable W] (r b : W → I → ℂ)
    (ho : ∀ z ∈ D, ∀ μ, IsOrdinaryWeight (σ z) i (fun y ↦ j (B y)) μ →
      ∃ w, (∀ y, μ y = r w y + z * b w y) ∧
        (χ.re < (r w x).re ∨ r w x = χ ∧ b w = η))
    (hl : ∀ c : I → ℂ, c x = χ → {z ∈ D | ∃ f : Dual ℂ V,
      (∃ v ∈ U, f v ≠ 0) ∧ (∀ X, ∀ v ∈ U, f (σ z (i X) v) = 0) ∧
      ∀ y, ∀ v ∈ U, f (σ z (j (B y)) v) = (c y + z * η y) • f v}.Countable) :
    ∃ S : Set (ℂ × ℂ), S.Countable ∧ (∀ k ∈ S, χ.re < k.1.re) ∧
      ∃ D' : Set ℂ, ¬D'.Countable ∧ ∀ z ∈ D', ∀ (μ : ℂ) (f : Dual ℂ V),
      (∃ v ∈ U, f v ≠ 0) → (∀ X, ∀ v ∈ U, f (σ z (i X) v) = 0) →
      (∀ v ∈ U, f (σ z (j (B x)) v) = μ • f v) → ∃ k ∈ S, μ = k.1 + z * k.2 := by
  let A := fun z y ↦ σ z (j (B y))
  have hc (z y y' v) : A z y (A z y' v) = A z y' (A z y v) :=
    cartan_commute t ((σ z).comp j) (B y) (B y') v
  have ha (z y X) : ∃ Y, ∀ v,
      A z y (σ z (i X) v) - σ z (i X) (A z y v) = σ z (i Y) v := by
    obtain ⟨Y,hY⟩ := hr.stable (B y) X
    have h := congrArg (σ z) hY
    rw [(σ z).map_lie,LieRing.of_associative_ring_bracket] at h
    exact ⟨Y,fun v ↦ LinearMap.congr_fun h v⟩
  have hα' (z k y v) :
      A z y (σ z (T k) v) - σ z (T k) (A z y v) = α k y • σ z (T k) v := by
    have h := congrArg (σ z) (hα k y)
    rw [(σ z).map_lie,LieRing.of_associative_ring_bracket,map_smul] at h
    exact LinearMap.congr_fun h v
  have hT' (z) : Submodule.span ℂ (Set.range ((σ z).comp i)) =
      Submodule.span ℂ (Set.range fun k ↦ σ z (T k)) := by
    have h := congrArg (Submodule.map (σ z).toLinearMap) hT
    rw [Submodule.map_span,Submodule.map_span,← Set.range_comp,← Set.range_comp] at h
    exact h
  obtain ⟨D',_,hd',h⟩ := relative_list (σ := fun z ↦ (σ z).comp i)
    U A (fun z k ↦ σ z (T k)) α x χ η hD hg (fun z _ ↦ hc z) (fun z _ ↦ ha z)
    hu hs (fun z _ ↦ hα' z) (fun z _ ↦ hT' z) hx r b
    (fun z hz μ f hf hu he ↦ ho z hz μ ⟨f,hf,hu,he⟩) hl
  let F := fun p : W × List R ↦ (r p.1 x + (p.2.map α).sum x,b p.1 x)
  refine ⟨{k ∈ Set.range F | χ.re < k.1.re},(Set.countable_range F).mono
    (fun _ h ↦ h.1),fun _ h ↦ h.2,D',hd',fun z hz μ f hn hf he ↦ ?_⟩
  obtain ⟨w,l,hw,hl⟩ := h z hz μ f hn hf he
  exact ⟨F (w,l),⟨Set.mem_range_self (w,l),hw⟩,hl⟩

end Langlands.HarishChandra.Jacquet
