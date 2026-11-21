import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicImageMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HermitianPositivityConstantRank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Complex.BigOperators

/-! # The rank of the compact multiplicity form of an intertwiner -/

noncomputable section

open Matrix Representation Module
open scoped ComplexConjugate ComplexOrder ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- Composing a positive definite sesquilinear form with a linear endomorphism
in the second argument gives a matrix of rank equal to the endomorphism rank.

Blueprint: unitary_shimura.compact_intertwiner_form_rank
-/
theorem rank_matrix_of_positiveSesquilinear_comp
    {N n : Type*} [AddCommGroup N] [Module ℂ N] [Fintype n]
    (B : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ) (hB : ∀ x ≠ 0, 0 < (B x x).re)
    (b : Basis n ℂ N) (T : Module.End ℂ N) :
    (Matrix.of (fun i j ↦ B (b i) (T (b j)))).rank = Module.finrank ℂ T.range := by
  classical
  let S : N →ₗ[ℂ] (n → ℂ) := LinearMap.pi (fun i ↦ B (b i))
  have hS : Function.Injective S := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have hf : B.flip x = 0 := by
      apply b.ext
      intro i
      exact congrFun hx i
    have hz : B x x = 0 := DFunLike.congr_fun hf x
    exact (hB x hn).ne' (by rw [hz]; rfl)
  let C := b.equivFun.symm.toLinearMap
  have hA : (Matrix.of (fun i j ↦ B (b i) (T (b j)))).mulVecLin = S.comp (T.comp C) := by
    apply LinearMap.ext
    intro x
    funext i
    change (∑ j, B (b i) (T (b j)) * x j) = B (b i) (T (b.equivFun.symm x))
    rw [b.equivFun_symm_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  change Module.finrank ℂ ((Matrix.of (fun i j ↦ B (b i) (T (b j)))).mulVecLin).range = _
  rw [hA, LinearMap.range_comp (T.comp C) S,
    LinearMap.range_comp_of_range_eq_top T b.equivFun.symm.range]
  exact (T.range.equivMapOfInjective S hS).finrank_eq.symm

set_option backward.isDefEq.respectTransparency false in
/-- The matrix of the positive compact pairing after inserting an
intertwiner has rank equal to the compact multiplicity in its image.
Self-adjointness for the compact pairing gives Hermitian symmetry.

Blueprint: unitary_shimura.compact_intertwiner_form_rank
-/
theorem rank_compactMultiplicityPairing_eq_finrank_image
    {E X K U V a n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
    [Group K] [TopologicalSpace K] [ChartedSpace X K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Fintype a] [Fintype n]
    {τ : Representation ℂ K U} {ρ : Representation ℂ K V}
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ v ≠ 0, 0 < (B v v).re)
    (u : Basis a ℂ U) (b : Basis n ℂ (τ.IntertwiningMap ρ)) (T : ρ.IntertwiningMap ρ) :
    let A := Matrix.of fun i j ↦ ∑ k, B (b i (u k)) (T (b j (u k)))
    A.rank = Module.finrank ℂ (τ.IntertwiningMap T.range.toRepresentation) ∧
      (B.IsSymm → (∀ v w, B (T v) w = B v (T w)) → A.IsHermitian) := by
  classical
  intro A
  let W := τ.IntertwiningMap ρ
  let ev (k : a) : W →ₗ[ℂ] V :=
    { toFun := fun f ↦ f (u k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ := ∑ k, (B.comp (ev k)).compl₂ (ev k)
  have hH (f g : W) : H f g = ∑ k, B (f (u k)) (g (u k)) := by
    simp only [H, LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply]
    rfl
  have hpos (f : W) (hf : f ≠ 0) : 0 < (H f f).re := by
    have hnon : ∃ k, f (u k) ≠ 0 := by
      by_contra! hz
      have he : f.toLinearMap = 0 := u.ext (fun k ↦ hz k)
      exact hf (DFunLike.ext _ _ fun w ↦ DFunLike.congr_fun he w)
    rw [hH, Complex.re_sum]
    refine Finset.sum_pos' (fun k _ ↦ ?_) ?_
    · by_cases h : f (u k) = 0
      · simp [h]
      · exact (hB _ h).le
    · obtain ⟨k, hk⟩ := hnon
      exact ⟨k, Finset.mem_univ _, hB _ hk⟩
  let L := IntertwiningMap.llcomp τ ρ ρ T
  have hmat : A = Matrix.of (fun i j ↦ H (b i) (L (b j))) := by
    ext i j
    simp only [Matrix.of_apply, hH]
    rfl
  obtain ⟨e⟩ := intertwiningMap_equiv_postcompRange_of_smoothLocallyFinite hτ hρ T
  refine ⟨?_, ?_⟩
  · rw [hmat, rank_matrix_of_positiveSesquilinear_comp H hpos]
    exact e.finrank_eq.symm
  · intro hsym hself
    ext i j
    change star (∑ k, B (b j (u k)) (T (b i (u k)))) =
      ∑ k, B (b i (u k)) (T (b j (u k)))
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro k _
    change starRingEnd ℂ (B (b j (u k)) (T (b i (u k)))) = _
    rw [hsym.eq, hself]

set_option backward.isDefEq.respectTransparency false in
/-- Constancy of the middle multiplicity in a two-block factorization
gives constancy of positivity for the continuous full multiplicity forms.

Blueprint: unitary_shimura.compact_intertwiner_form_rank
-/
theorem posSemidef_compactMultiplicityPairing_of_continuous_of_interblock
    {E X K U V a n S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
    [Group K] [TopologicalSpace K] [ChartedSpace X K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Fintype a] [Fintype n] [TopologicalSpace S] [PreconnectedSpace S]
    {τ : Representation ℂ K U} {ρ : Representation ℂ K V}
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ v ≠ 0, 0 < (B v v).re) (hsym : B.IsSymm)
    (u : Basis a ℂ U) (b : Basis n ℂ (τ.IntertwiningMap ρ))
    (A D C : S → ρ.IntertwiningMap ρ)
    (hA : ∀ x, Function.Surjective (fun f : τ.IntertwiningMap ρ ↦ (A x).comp f))
    (hC : ∀ x, Function.Injective (fun f : τ.IntertwiningMap ρ ↦ (C x).comp f))
    (m : ℕ) (hD : ∀ x, Module.finrank ℂ (τ.IntertwiningMap (D x).range.toRepresentation) = m)
    (x₀ : S) :
    let T (x : S) := (C x).comp ((D x).comp (A x))
    let M (x : S) := Matrix.of fun i j ↦ ∑ k, B (b i (u k)) (T x (b j (u k)))
    (∀ x v w, B (T x v) w = B v (T x w)) →
      Continuous M → (M x₀).PosSemidef → ∀ x, (M x).PosSemidef := by
  intro T M hself hcont hpos x
  have hmat (y : S) :=
    rank_compactMultiplicityPairing_eq_finrank_image hτ hρ B hB u b (T y)
  have hrank (y : S) : (M y).rank = m := by
    obtain ⟨e⟩ := typeACompactMultiplicity_range_composition hτ hρ hρ
      (A y) (D y) (C y) (hA y) (hC y)
    exact (hmat y).1.trans (e.finrank_eq.symm.trans (hD y))
  exact posSemidef_of_continuous_of_rank_eq M hcont
    (fun y ↦ (hmat y).2 hsym (hself y)) m hrank hpos x

end Langlands.RealCoveringGroups
