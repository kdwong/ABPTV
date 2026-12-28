import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RealMinimalSum
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealComplementBasis

/-! # A basis lifted by real vectors of nonpositive weights -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet HarishChandra.Parabolic

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  (S : SplitCartan P Δ Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 2300000 in
/-- Real homogeneous lifts can be chosen simultaneously with the compact basis.

Blueprint: unitary_shimura.homogeneous_compact_basis
-/
theorem SplitCartan.homogeneous_compact_basis (N M : Set g)
    (roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (neg : ∀ Y ∈ M, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = -((c * x (R.root h) : ℝ) : ℂ) • Y)
    (ht : Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤)
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (ha : ∀ x, σ (S.A x) = S.A x) (hk : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (hc : IsCompl (Submodule.span ℂ N ⊔ Submodule.span ℂ (Set.range S.A))
      (Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))) :
    ∃ (n : ℕ) (Y : Basis (Fin n) ℂ P.group.Lie) (T : Fin n → g) (γ : Fin n → U),
      (∀ i, Y i ∈ Submodule.span ℝ (Set.range Z)) ∧ (∀ i, σ (T i) = T i) ∧
      (∀ i, γ i = 0 ∨ ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧ γ i = c • R.root h) ∧
      (∀ x i, ⁅S.A x,T i⁆ = -(x (γ i) : ℂ) • T i) ∧
      ∀ i, T i + P.embedding (Y i) ∈ Submodule.span ℂ N ⊔ Submodule.span ℂ (Set.range S.A) := by
  have := P.finite
  have : Module.Finite ℂ P.group.Lie := Module.Finite.of_injective P.embedding.toLinearMap P.injective
  let L := {V : g | ∃ γ : U,
    (γ = 0 ∨ ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧ γ = c • R.root h) ∧
      ∀ x : Dual ℝ U, ⁅S.A x,V⁆ = -(x γ : ℂ) • V}
  have hl (V) (hv : V ∈ L) : V + σ V ∈ L ∧ Complex.I • (V - σ V) ∈ L := by
    obtain ⟨γ,hγ,he⟩ := hv
    have he' (x) : ⁅S.A x,σ V⁆ = -(x γ : ℂ) • σ V := by
      have h := congrArg σ (he x)
      rw [hb,ha,map_smulₛₗ,map_neg,Complex.conj_ofReal] at h
      exact h
    exact ⟨⟨γ,hγ,fun x ↦ by rw [lie_add,he,he',smul_add]⟩,
      ⟨γ,hγ,fun x ↦ by rw [lie_smul,lie_sub,he,he',← smul_sub,smul_comm]⟩⟩
  have hm : Submodule.span ℂ M ≤ Submodule.span ℂ L := by
    apply Submodule.span_mono
    intro V hv
    obtain ⟨h,c,hh,hc,he⟩ := neg V hv
    exact ⟨c • R.root h,Or.inr ⟨h,c,hh,hc,rfl⟩,fun x ↦ by rw [he,map_smul,smul_eq_mul]⟩
  have hz : (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) ≤ Submodule.span ℂ L := by
    intro V hv
    refine Submodule.subset_span ⟨0,Or.inl rfl,fun x ↦ ?_⟩
    rw [map_zero,Complex.ofReal_zero,neg_zero,zero_smul]
    exact (Submodule.mem_iInf _).mp hv x
  have hg : Submodule.span ℂ N ⊔ Submodule.span ℂ (Set.range S.A) ⊔ Submodule.span ℂ L = ⊤ := by
    apply top_unique
    rw [← ht]
    exact sup_le (sup_le (le_sup_left.trans le_sup_left) (hm.trans le_sup_right))
      (hz.trans le_sup_right)
  obtain ⟨n,Y,T,h⟩ := real_complement_basis σ hσ _ (S.real_minimal_sum N M roots neg ht hb ha)
    P.embedding.toLinearMap P.injective Z hk S.span hc L hl hg
  choose γ hγ he using fun i ↦ (show T i ∈ L from (h i).2.1)
  exact ⟨n,Y,T,γ,fun i ↦ (h i).1,fun i ↦ (h i).2.2.1,hγ,fun x i ↦ he i x,fun i ↦ (h i).2.2.2⟩

end Langlands.RealCoveringGroups.StandardIntegral
