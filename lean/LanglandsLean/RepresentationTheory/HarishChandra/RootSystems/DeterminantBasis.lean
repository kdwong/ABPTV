import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitRadicals
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SpectralProjection

/-! # The negative spectral subspace of the Iwasawa expansion -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic

variable {ι U W K J g : Type*} [Fintype ι]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 2400000 in
/-- The nonzero weights of the homogeneous generators give the quotient basis.
Projection along the parabolic yields all the bracket identities.

Blueprint: unitary_shimura.determinant_basis
-/
theorem determinant_basis (S : SplitCartan P Δ Z) (N M : Set g)
    {δ : Dual ℝ U} (hδ : ∀ j ∈ Δ.support, 0 < δ (R.root j))
    (roots : ∀ Y ∈ N, ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y)
    (X : J → g) (γ : J → U)
    (positive : ∀ j, γ j = 0 ∨ ∃ h : ι, ∃ c : ℝ, Δ.IsPos h ∧ 0 < c ∧ γ j = c • R.root h)
    (weights : ∀ x j, ⁅S.A x,X j⁆ = -(x (γ j) : ℂ) • X j)
    (opposite : M = Set.range fun j : {j // γ j ≠ 0} ↦ X j.val)
    (r : J → Dual ℂ g) (dual : ∀ i j, r j (X i) = if i = j then 1 else 0)
    (ht : Submodule.span ℂ N ⊔ Submodule.span ℂ M ⊔
      (⨅ y, LinearMap.ker (ad ℂ g (S.A y))) = ⊤) :
    ∃ (n : ℕ) (f : Fin n → g) (p : g →ₗ[ℂ] Fin n → ℂ) (α : Fin n → ι) (c : Fin n → ℝ),
      (∀ i j, p (f i) j = if i = j then 1 else 0) ∧
      (∀ x y, p y = 0 → p ⁅S.A x,y⁆ = 0) ∧
      (∀ Y ∈ N, ∀ y, p y = 0 → p ⁅Y,y⁆ = 0) ∧
      (∀ j i, ⁅X j,f i⁆ ∈ Submodule.span ℂ (Set.range f)) ∧
      (Submodule.span ℂ (Set.range f) =
        ⨆ z ∈ {z : ℂ | z.re < 0}, (ad ℂ g (S.A δ)).eigenspace z) ∧
      (∀ i, Δ.IsPos (α i)) ∧ (∀ i, 0 < c i) ∧
      ∀ x j, ⁅S.A x,f j⁆ = -((c j * x (R.root (α j)) : ℝ) : ℂ) • f j := by
  let n := Fintype.card {j // γ j ≠ 0}
  let e : Fin n ≃ {j // γ j ≠ 0} := (Fintype.equivFin _).symm
  let f := fun i ↦ X (e i).val
  let q : g →ₗ[ℂ] Fin n → ℂ := LinearMap.pi fun j ↦ r (e j).val
  have hq (i j) : q (f i) j = if i = j then 1 else 0 := by
    change r (e j).val (X (e i).val) = _
    rw [dual]
    simp only [Subtype.val_inj,e.injective.eq_iff]
  choose α c hα hc he using fun i ↦ (positive (e i).val).resolve_left (e i).property
  have hw (x j) : ⁅S.A x,f j⁆ = -((c j * x (R.root (α j)) : ℝ) : ℂ) • f j := by
    unfold f
    rw [weights,he,map_smul,smul_eq_mul]
  have hf (i) : ∃ z : ℂ, z.re < 0 ∧ ⁅S.A δ,f i⁆ = z • f i := by
    refine ⟨_,?_,hw δ i⟩
    rw [Complex.neg_re,Complex.ofReal_re,neg_lt_zero]
    exact mul_pos (hc i) (restricted_strict hδ (hα i))
  have hn (Y) (hY : Y ∈ N) : ∃ z : ℂ, 0 < z.re ∧ ⁅S.A δ,Y⁆ = z • Y := by
    obtain ⟨j,d,hj,hd,hw'⟩ := roots Y hY
    exact ⟨_,by rw [Complex.ofReal_re]; exact mul_pos hd (restricted_strict hδ hj),hw' δ⟩
  have hm : M = Set.range f := by
    rw [opposite]
    ext Y
    refine ⟨?_,?_⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨e i,rfl⟩
  rw [hm] at ht
  obtain ⟨hl,p,hp,hk,hs⟩ := spectral_projection (S.A δ) f q hq hf N hn _
    (fun Y h ↦ (Submodule.mem_iInf _).mp h δ) ht
  refine ⟨n,f,p,α,c,hp,?_,?_,?_,hl,hα,hc,hw⟩
  · intro x
    exact hk _ 0 le_rfl ((S.abelian _ (S.split δ) _ (S.split x)).trans (zero_smul ℂ _).symm)
  · intro Y hY
    obtain ⟨z,hz,h⟩ := hn Y hY
    exact hk _ z hz.le h
  intro j i
  refine hs _ _ ?_ (weights δ j) _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [Complex.neg_re,Complex.ofReal_re,neg_nonpos]
  rcases positive j with he | ⟨k,d,hk,hd,he⟩
  · rw [he,map_zero]
  rw [he,map_smul,smul_eq_mul]
  exact (mul_pos hd (restricted_strict hδ hk)).le

end Langlands.RealCoveringGroups.StandardIntegral
