import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRankOneSL2
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverHomomorphism
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.StronglyOrthogonalRotations
import LieGroups.GraphIntegrationLocalDiffeomorph
import Mathlib.Algebra.Lie.Classical
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! The original rank-one group and its connected double cover. -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal Matrix Module RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- The rank-one matrix Lie algebra of type B has dimension at most three. -/
theorem typeB_finrank_le_three_rank_one :
    Module.finrank ℝ (typeB (Fin 1) ℝ) ≤ 3 := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let U := Unit ⊕ Fin 1
  let I := U ⊕ Fin 1
  let D : Matrix I I ℝ := indefiniteDiagonal U (Fin 1) ℝ
  let L := so' U (Fin 1) ℝ
  let e : I ≃ Fin 3 := Fintype.equivOfCardEq (by simp [I, U])
  let B : L →ₗ[ℝ] Matrix I I ℝ :=
    { toFun := fun x ↦ D * x.val
      map_add' := fun x y ↦ by
        change D * (x.val + y.val) = D * x.val + D * y.val
        exact mul_add _ _ _
      map_smul' := fun c x ↦ by
        change D * (c • x.val) = c • (D * x.val)
        exact Matrix.mul_smul _ _ _ }
  have hDTranspose : Dᵀ = D := Matrix.diagonal_transpose _
  have hD : D * D = 1 := by
    let d : I → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    change Matrix.diagonal d * Matrix.diagonal d = 1
    rw [Matrix.diagonal_mul_diagonal]
    have hd : (fun i ↦ d i * d i) = (fun _ ↦ (1 : ℝ)) := by
      funext i
      cases i <;> norm_num [d]
    rw [hd, Matrix.diagonal_one]
  have hskew (x : L) : (B x)ᵀ = -(B x) := by
    have hx := x.property
    have hx' : x.valᵀ * D = D * (-x.val) := by
      simpa only [L, so', mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint,
        Matrix.IsAdjointPair] using hx
    change (D * x.val)ᵀ = -(D * x.val)
    rw [Matrix.transpose_mul, hDTranspose, hx', mul_neg]
  have hdiag (x : L) (j : I) : B x j j = 0 := by
    have h := congrArg (fun A : Matrix I I ℝ ↦ A j j) (hskew x)
    change B x j j = -B x j j at h
    linarith
  have hrefl (x : L) (i j : I) : B x j i = -B x i j :=
    congrArg (fun A : Matrix I I ℝ ↦ A i j) (hskew x)
  let pick (i j : Fin 3) : L →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ B x (e.symm i) (e.symm j)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  let T : L →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![pick 0 1, pick 0 2, pick 1 2]
  have hT : Function.Injective T := by
    intro x y h
    have h01 : B x (e.symm 0) (e.symm 1) = B y (e.symm 0) (e.symm 1) := congrFun h 0
    have h02 : B x (e.symm 0) (e.symm 2) = B y (e.symm 0) (e.symm 2) := congrFun h 1
    have h12 : B x (e.symm 1) (e.symm 2) = B y (e.symm 1) (e.symm 2) := congrFun h 2
    have hxy : B x = B y := by
      apply Matrix.ext
      intro i j
      obtain ⟨i, rfl⟩ := e.symm.surjective i
      obtain ⟨j, rfl⟩ := e.symm.surjective j
      fin_cases i <;> fin_cases j
      · rw [hdiag, hdiag]
      · exact h01
      · exact h02
      · change B x (e.symm 1) (e.symm 0) = B y (e.symm 1) (e.symm 0)
        rw [hrefl x (e.symm 0) (e.symm 1), hrefl y (e.symm 0) (e.symm 1), h01]
      · rw [hdiag, hdiag]
      · exact h12
      · change B x (e.symm 2) (e.symm 0) = B y (e.symm 2) (e.symm 0)
        rw [hrefl x (e.symm 0) (e.symm 2), hrefl y (e.symm 0) (e.symm 2), h02]
      · change B x (e.symm 2) (e.symm 1) = B y (e.symm 2) (e.symm 1)
        rw [hrefl x (e.symm 1) (e.symm 2), hrefl y (e.symm 1) (e.symm 2), h12]
      · rw [hdiag, hdiag]
    apply Subtype.ext
    have hx : D * (B x) = x.val := by change D * (D * x.val) = _; rw [← mul_assoc, hD, one_mul]
    have hy : D * (B y) = y.val := by change D * (D * y.val) = _; rw [← mul_assoc, hD, one_mul]
    rw [← hx, ← hy, hxy]
  let eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ L := typeBEquivSo' (Fin 1) ℝ
  rw [eB.toLinearEquiv.finrank_eq]
  simpa using LinearMap.finrank_le_finrank_of_injective hT

section Cover

variable {G E W A F : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ConnectedSpace G]
  [Group E] [TopologicalSpace E] [T2Space E] [IsTopologicalGroup E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace W G] [LieGroup 𝓘(ℝ, W) ∞ G] [ChartedSpace A E] [LieGroup 𝓘(ℝ, A) ∞ E]
  (C : AlgebraicDoubleCover G E) (hC : IsLieGroupDoubleCover
    (IG := 𝓘(ℝ, W)) (IE := 𝓘(ℝ, A)) C)

local notation "ISL" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "IG" => 𝓘(ℝ, W)
local notation "IE" => 𝓘(ℝ, A)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "U" => (Sl2UniversalCover ⧸ sl2FourPiSubgroup)

include hC in
/-- A nonzero normalized rank-one differential in a group of type B at
rank one is an isomorphism. A nontrivial lifted full turn then identifies
the original double cover with the connected double cover of real SL2,
including the prescribed compact curve. -/
theorem exists_typeB_rankOne_originalCoverComparison
    (eB : typeB (Fin 1) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (K : Subgroup G) [ChartedSpace F (C.preimage K)]
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (hφ : φ ≠ 0)
    (γ : ℝ → C.preimage K)
    (hγ : IsNormalizedRootRotation («IG» := IG) (IK := 𝓘(ℝ, F))
      (C.proj.comp (C.preimage K).subtype) φ γ)
    (hi : ContMDiff 𝓘(ℝ, F) IG ∞ (C.proj.comp (C.preimage K).subtype))
    (f : RealSL 2 →* G) (hf : ContMDiff ISL IG ∞ f)
    (hdf : ∀ X : GroupLieAlgebra ISL (RealSL 2), mfderiv ISL IG f 1 X = φ (sl2TangentLieEquiv X))
    (hperiod : (γ (2 * Real.pi) : E) = C.z) :
    ∃ (e : RealSL 2 ≃ₜ* G) (E₀ : U ≃ₜ* E),
      e.toMonoidHom = f ∧ ContMDiff ISL IE ∞ E₀ ∧ ContMDiff IE ISL ∞ E₀.symm ∧
      C.proj.comp E₀.toMonoidHom = f.comp sl2DoubleCover.proj ∧
      E₀ sl2DoubleCover.z = C.z ∧
      ∀ t : ℝ, E₀ (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t) = γ t := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let : ConnectedSpace (RealSL 2) := sl2IwasawaHomeomorph.symm.surjective.connectedSpace
    sl2IwasawaHomeomorph.symm.continuous
  let : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ W)
  have hupper : Module.finrank ℝ 𝔤 ≤ 3 := by
    rw [← eB.toLinearEquiv.finrank_eq]
    exact typeB_finrank_le_three_rank_one
  have hr : Module.finrank ℝ (SpecialLinear.sl (Fin 2) ℝ) = 3 := by
    rw [Module.finrank_eq_card_basis (TauCeti.slFinTwoBasis ℝ), Fintype.card_fin]
  have hinj := sl2Hom_injective_of_ne_zero φ hφ
  have hlower := LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) hinj
  rw [hr] at hlower
  let f₀ := LinearEquiv.ofInjectiveOfFinrankEq φ.toLinearMap hinj (hr.trans (le_antisymm hupper hlower).symm)
  have hbij : Function.Bijective (LieGroups.homLieDifferential (I := ISL) (J := IG) f) := by
    have he : (LieGroups.homLieDifferential (I := ISL) (J := IG) f :
        GroupLieAlgebra ISL (RealSL 2) → 𝔤) =
        f₀ ∘ sl2TangentLieEquiv := funext hdf
    rw [he]
    exact f₀.bijective.comp sl2TangentLieEquiv.bijective
  have hfLocal := LieGroups.isLocalDiffeomorph_hom_of_bijective_differential f hf hbij
  have hγtwo : (γ (2 * Real.pi) : E) = (γ Real.pi : E)^2 := by
    rw [two_mul, hγ.2.2.1, pow_two]
    rfl
  have hneg : f (-1) ≠ 1 := by
    intro he
    have hπ := hγ.project_pi_eq_map_neg_one hi f hf hdf
    change C.proj (γ Real.pi : E) = f (-1) at hπ
    rw [he] at hπ
    have hsq : (γ Real.pi : E)^2 = 1 := by
      rcases (C.kernel_iff _).mp hπ with h | h
      · rw [h, one_pow]
      · rw [h, pow_two, C.z_mul_z]
    exact C.z_ne_one (hperiod.symm.trans (hγtwo.trans hsq))
  obtain ⟨e, he⟩ := exists_realSL2_mulHomeomorph_of_local_of_neg_one f
    hfLocal.isLocalHomeomorph hneg
  obtain ⟨F₀, ⟨hF₀, hFp⟩, _⟩ := existsUnique_smooth_rankOneCoverLift C hC.1 f
    hC.isLocalDiffeomorph hf
  have hrot := rootRotation_eq_sl2RotationLift_of_differential sl2DoubleCover
    sl2DoubleCover_isCoveringMap C hC.1 K φ γ hγ hi F₀ hF₀.continuous f hf hFp hdf
  have hFz : F₀ sl2DoubleCover.z = C.z := by
    rw [← sl2RotationLift_two_pi_eq_z sl2DoubleCover sl2DoubleCover_isCoveringMap]
    exact (congrFun hrot _).symm.trans hperiod
  have hFp' (x : U) : C.proj (F₀ x) = f (sl2DoubleCover.proj x) := DFunLike.congr_fun hFp x
  have hfbij : Function.Bijective f := by rw [← he]; exact e.bijective
  have hFi : Function.Injective F₀ := by
    apply (F₀.ker_eq_bot_iff).mp
    apply bot_unique
    intro x hx
    have hp : sl2DoubleCover.proj x = 1 := hfbij.injective (by rw [← hFp', show F₀ x = 1 from hx, map_one, map_one])
    rcases (sl2DoubleCover.kernel_iff x).mp hp with h | h
    · exact h
    · subst x
      exact (C.z_ne_one (hFz.symm.trans hx)).elim
  have hFs : Function.Surjective F₀ := by
    intro y
    obtain ⟨v, hv⟩ := hfbij.surjective (C.proj y)
    obtain ⟨x, hx⟩ := sl2DoubleCover.surjective v
    rcases (C.same_fibre_iff y (F₀ x)).mp ((hFp' x).trans (congrArg f hx) |>.trans hv).symm with h | h
    · exact ⟨x, h.symm⟩
    · exact ⟨sl2DoubleCover.z * x, by rw [map_mul, hFz]; exact h.symm⟩
  have hc : (C.proj : E → G) ∘ F₀ = f ∘ sl2DoubleCover.proj := funext hFp'
  have hFo : IsOpenMap F₀ := by
    have hl : IsLocalHomeomorph ((C.proj : E → G) ∘ F₀) := hc.symm ▸
      hfLocal.isLocalHomeomorph.comp sl2DoubleCover_isCoveringMap.isLocalHomeomorph
    exact (hl.of_comp hC.1.isLocalHomeomorph hF₀.continuous).isOpenMap
  let E₀ := MulEquiv.ofBijective F₀ ⟨hFi, hFs⟩
  let E₁ : U ≃ₜ* E := ⟨E₀, hF₀.continuous,
    (E₀.toEquiv.toHomeomorphOfContinuousOpen hF₀.continuous hFo).continuous_symm⟩
  have hE₁s : ContMDiff IE ISL ∞ E₁.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom E₁.symm.toMonoidHom E₁.symm.continuous
  exact ⟨e, E₁, he, hF₀, hE₁s, hFp, hFz, fun t ↦ (congrFun hrot t).symm⟩

end Cover

end Langlands.RealCoveringGroups
