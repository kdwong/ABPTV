import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductSplitCartan
import Mathlib.Algebra.Lie.Classical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactProductCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalDiagonalLieCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation

/-! # The compact image of an orthogonal graph -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix
open scoped Matrix Matrix.Norms.Operator

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "B" => LieAlgebra.Orthogonal.indefiniteDiagonal T J ℝ

/-- The signature form in its positive and negative blocks. -/
theorem indefiniteDiagonal_eq_fromBlocks :
    B = Matrix.fromBlocks (1 : Matrix T T ℝ) 0 0 (- (1 : Matrix J J ℝ)) := by
  ext (i | i) (j | j) <;>
    simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply, Matrix.one_apply] <;>
    split_ifs <;> simp_all

private theorem toBlocks₁₁_det_ne_zero_of_preserves_signature (g : M)
    (hg : gᵀ * B * g = B) : g.toBlocks₁₁.det ≠ 0 := by
  classical
  let P := g.toBlocks₁₁
  let R := g.toBlocks₂₁
  have hGram : Pᵀ * P = 1 + Rᵀ * R := by
    apply sub_eq_iff_eq_add.mp
    have h := congrArg (fun A : M ↦ A.toBlocks₁₁) hg
    rw [indefiniteDiagonal_eq_fromBlocks, ← Matrix.fromBlocks_toBlocks g, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
    simpa [P, R, Matrix.toBlocks_fromBlocks₁₁, sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_neg]
      using h
  have hzero (v : T → ℝ) (hv : P *ᵥ v = 0) : v = 0 := by
    have h := congrArg (fun A : Matrix T T ℝ ↦ v ⬝ᵥ (A *ᵥ v)) hGram
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_add, Matrix.dotProduct_transpose_mulVec, hv, dotProduct_zero] at h
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hrr : 0 ≤ (R *ᵥ v) ⬝ᵥ (R *ᵥ v) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((R *ᵥ v) i)
    exact dotProduct_self_eq_zero.mp (by linarith)
  have hinj : Function.Injective (fun v : T → ℝ ↦ P *ᵥ v) := by
    intro v w h
    change P *ᵥ v = P *ᵥ w at h
    apply sub_eq_zero.mp
    apply hzero
    rw [Matrix.mulVec_sub, h, sub_self]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj))

set_option backward.isDefEq.respectTransparency false in
/-- The upper-left block of a connected family of signature-preserving
matrices through the identity has positive determinant.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem orthogonalMatrix_toBlocks₁₁_det_pos_of_connected
    {X : Type*} [TopologicalSpace X] [ConnectedSpace X] (x₀ : X)
    (f : X → M) (hf : Continuous f) (h₀ : f x₀ = 1)
    (hform : ∀ x, (f x)ᵀ * B * f x = B) (x : X) :
    0 < (f x).toBlocks₁₁.det := by
  let d (y : X) := (f y).toBlocks₁₁.det
  have hblock : Continuous (fun y ↦ (f y).toBlocks₁₁) := continuous_matrix fun i j ↦ by
    change Continuous (fun y ↦ f y (.inl i) (.inl j))
    exact hf.matrix_elem (.inl i) (.inl j)
  have hd : Continuous d := hblock.matrix_det
  have h₁ : d x₀ = 1 := by
    change (f x₀).toBlocks₁₁.det = 1
    have hone : (1 : M).toBlocks₁₁ = (1 : Matrix T T ℝ) := by
      ext i j
      simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    rw [h₀, hone, Matrix.det_one]
  have hne (y : X) : d y ≠ 0 := toBlocks₁₁_det_ne_zero_of_preserves_signature _ (hform y)
  change 0 < d x
  by_contra! hx
  have hr := (isPreconnected_range hd).ordConnected.out (Set.mem_range_self x)
    (show (1 : ℝ) ∈ Set.range d from ⟨x₀, h₁⟩)
    (show (0 : ℝ) ∈ Set.Icc (d x) 1 from ⟨hx, zero_le_one⟩)
  obtain ⟨y, hy⟩ := hr
  exact hne y hy

end

open Matrix LieAlgebra LieAlgebra.Orthogonal LieGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "B" => indefiniteDiagonal T J ℝ
local notation "𝔬" => so' T J ℝ
local notation "SO" X:arg => (Matrix.specialOrthogonalGroup X ℝ : Type _)
local notation "Kₘ" => (SO T × SO J)
local notation "Iₘ" => 𝓘(ℝ, M)
set_option quotPrecheck false in
local notation "V₀" X:arg => ↥(LieAlgebra.Orthogonal.so X ℝ).toSubmodule
set_option quotPrecheck false in
local notation "I₀" => ModelWithCorners.prod 𝓘(ℝ, V₀ T) 𝓘(ℝ, V₀ J)

local instance (priority := 2000) orthogonalGraphMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Embed the compact orthogonal product into the matrix units by its two blocks. -/
def orthogonalProductBlockUnits : Kₘ →* Mˣ :=
  (show Kₘ →* M from
    { toFun := orthogonalProductBlockMatrix
      map_one' := by simp [orthogonalProductBlockMatrix, Matrix.fromBlocks_one]
      map_mul' := by intro x y; simp [orthogonalProductBlockMatrix, Matrix.fromBlocks_multiply] }).toHomUnits

theorem orthogonalProductBlockUnits_injective :
    Function.Injective (orthogonalProductBlockUnits (T := T) (J := J)) := by
  intro x y h
  exact orthogonalProductBlockMatrix_injective (congrArg (fun z : Mˣ ↦ (z : M)) h)

theorem contMDiff_orthogonalProductBlockUnits :
    ContMDiff I₀ Iₘ ∞ (orthogonalProductBlockUnits (T := T) (J := J)) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  let e : ((T ⊕ J) → (T ⊕ J) → ℝ) →L[ℝ] M :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  refine e.contMDiff.comp (contMDiff_pi_space.mpr fun i ↦ contMDiff_pi_space.mpr fun j ↦ ?_)
  rcases i with i | i <;> rcases j with j | j
  · exact (contMDiff_specialOrthogonalCayley_entry i j).comp contMDiff_fst
  · exact contMDiff_const
  · exact contMDiff_const
  · exact (contMDiff_specialOrthogonalCayley_entry i j).comp contMDiff_snd

set_option backward.isDefEq.respectTransparency false in
private theorem orthogonalGram_eq_one_of_conjugation_transpose
    (hn : 2 < Fintype.card (T ⊕ J)) (U : Mˣ) (hdet : (U : M).det = 1)
    (h : ∀ X : 𝔬,
      ((U : M) * (X : M) * (↑U⁻¹ : M))ᵀ = (U : M) * (X : M)ᵀ * (↑U⁻¹ : M)) :
    (U : M)ᵀ * (U : M) = 1 := by
  let s : T ⊕ J → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hs (i : T ⊕ J) : s i ≠ 0 := by cases i <;> norm_num [s]
  let Q : M := (U : M)ᵀ * (U : M)
  have hQ : Qᵀ = Q := by simp [Q, Matrix.transpose_mul]
  have hcomm (X : M) (hX : X ∈ skewAdjointMatricesLieSubalgebra (diagonal s)) : Commute Q X := by
    have hX' := h ⟨X, hX⟩
    change ((U : M) * X * (↑U⁻¹ : M))ᵀ = (U : M) * Xᵀ * (↑U⁻¹ : M) at hX'
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at hX'
    have he : Q * Xᵀ = Xᵀ * Q := by
      calc
        Q * Xᵀ = (U : M)ᵀ * ((U : M) * Xᵀ * (↑U⁻¹ : M)) * (U : M) := by
          simp only [Q, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        _ = (U : M)ᵀ * ((↑U⁻¹ : M)ᵀ * (Xᵀ * (U : M)ᵀ)) * (U : M) := by rw [← hX']
        _ = Xᵀ * Q := by
          rw [← Matrix.mul_assoc (U : M)ᵀ (↑U⁻¹ : M)ᵀ, ← Matrix.transpose_mul,
            Units.inv_mul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc]
    change Q * X = X * Q
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ] using
      (congrArg Matrix.transpose he).symm
  obtain ⟨c, hc⟩ := eq_smul_one_of_commutes_skewAdjoint_diagonal hn s hs Q hcomm
  obtain ⟨i, _, _, _⟩ := Fintype.two_lt_card_iff.mp hn
  have hc₀ : 0 ≤ c := by
    have hi : 0 ≤ Q i i := by
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((U : M) k i)
    simpa [hc, Matrix.smul_apply, Matrix.one_apply_eq] using hi
  have hdQ : Q.det = 1 := by simp [Q, Matrix.det_mul, Matrix.det_transpose, hdet]
  have hpow : c ^ Fintype.card (T ⊕ J) = 1 := by
    simpa [hc, Matrix.det_smul] using hdQ
  let : Nonempty (T ⊕ J) := ⟨i⟩
  have hc₁ : c = 1 := (pow_left_inj₀ hc₀ zero_le_one Fintype.card_ne_zero).mp
    (hpow.trans (one_pow _).symm)
  change Q = 1
  rw [hc, hc₁, one_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem mem_range_orthogonalProductBlockUnits
    (U : Mˣ) (hB : (U : M)ᵀ * B * (U : M) = B) (hU : (U : M)ᵀ * (U : M) = 1)
    (hd : (U : M).det = 1) (hpos : 0 < (U : M).toBlocks₁₁.det) :
    U ∈ (orthogonalProductBlockUnits (T := T) (J := J)).range := by
  let P := (U : M).toBlocks₁₁
  let Q := (U : M).toBlocks₂₂
  have hb : (U : M) = Matrix.fromBlocks P 0 0 Q :=
    orthogonalMatrix_blockDiagonal_of_preserves_both U hB hU
  have ho : Pᵀ * P = 1 ∧ Qᵀ * Q = 1 := by
    rw [hb, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hU
    obtain ⟨hp, _, _, hq⟩ := Matrix.fromBlocks_inj.mp hU
    simpa using And.intro hp hq
  have hp : P.det = 1 := by
    have hh : P.det * P.det = 1 := by
      simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det ho.1
    rcases mul_eq_zero.mp (show (P.det - 1) * (P.det + 1) = 0 by nlinarith) with h | h
    · exact sub_eq_zero.mp h
    · change 0 < P.det at hpos
      linarith
  have hq : Q.det = 1 := by
    rw [hb, Matrix.det_fromBlocks_zero₂₁, hp, one_mul] at hd
    exact hd
  let p : SO T := ⟨P, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr ho.1, hp⟩⟩
  let q : SO J := ⟨Q, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr ho.2, hq⟩⟩
  exact ⟨(p, q), Units.ext hb.symm⟩

section Graph

variable {E H E' H' S G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [CompleteSpace E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [Group S] [TopologicalSpace S] [ConnectedSpace S] [ChartedSpace H S] [LieGroup I ∞ S]
  [Group G] [TopologicalSpace G] [ChartedSpace H' G] [LieGroup I' ∞ G]
  [BoundarylessManifold I' G] [T2Space G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
/-- The compact inverse image on the orthogonal graph maps onto the
block product of the special orthogonal groups.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem orthogonalGraph_image_fixed_eq_compactProduct
    (hn : 2 < Fintype.card (T ⊕ J))
    (p : S →* G) (hp : ContMDiff I I' ∞ p)
    (hdp : Function.Surjective (homLieDifferential (I := I) (J := I') p))
    (f : S →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (hform : ∀ x, (f x : M)ᵀ * B * (f x : M) = B)
    (hdet : ∀ x, (f x : M).det = 1)
    (d : GroupLieAlgebra I' G ≃ₗ⁅ℝ⁆ 𝔬)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      (d (homLieDifferential (I := I) (J := I') p X) : M))
    (θ : MulAut G) (hθ : ContMDiff I' I' ∞ θ) (hθi : ContMDiff I' I' ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hθ hθi X) : M) = -(d X : M)ᵀ)
    (hexp : ∀ X : GroupLieAlgebra I' G, ∃ x : S,
      p x = lieGroupExp (I := I') X ∧ (f x : M) = NormedSpace.exp (d X : M)) :
    ((cartanFixedSubgroup θ).comap p).map f =
      (orthogonalProductBlockUnits (T := T) (J := J)).range := by
  classical
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  let L := (cartanFixedSubgroup θ).comap p
  let q := orthogonalProductBlockUnits (T := T) (J := J)
  have hAd (x : S) (Y : GroupLieAlgebra I' G) :
      (f x : M) * (d Y : M) * (↑(f x)⁻¹ : M) = (d (lieAdjoint (I := I') (p x) Y) : M) := by
    obtain ⟨X, hX⟩ := hdp Y
    have h := congrArg (fun Z ↦ (d Z : M))
      (homLieDifferential_adjoint p hp x X)
    rw [← hd, hX] at h
    change unitsLieAlgebraEquiv
      (homLieDifferential (I := I) (J := Iₘ) f (lieAdjoint (I := I) x X)) = _ at h
    rw [homLieDifferential_adjoint f hf, unitsLieAlgebraEquiv_lieAdjoint] at h
    change (f x : M) * matrixGroupLieDifferential f hf X * (↑(f x)⁻¹ : M) = _ at h
    rwa [hd, hX] at h
  change L.map f = q.range
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hfix : θ (p x) = p x := hx
    have hcomm (Y : GroupLieAlgebra I' G) :
        mulAutDifferential θ hθ hθi (lieAdjoint (I := I') (p x) Y) =
          lieAdjoint (I := I') (p x) (mulAutDifferential θ hθ hθi Y) := by
      change homLieDifferential (I := I') (J := I') θ.toMonoidHom
        (lieAdjoint (I := I') (p x) Y) = _
      rw [homLieDifferential_adjoint θ.toMonoidHom hθ]
      change lieAdjoint (I := I') (θ (p x)) (mulAutDifferential θ hθ hθi Y) = _
      rw [hfix]
    have horth : (f x : M)ᵀ * (f x : M) = 1 := by
      apply orthogonalGram_eq_one_of_conjugation_transpose hn _ (hdet x)
      intro Z
      obtain ⟨Y, rfl⟩ := d.surjective Z
      have h := congrArg (fun X : GroupLieAlgebra I' G ↦ (d X : M)) (hcomm Y)
      rw [hθd, ← hAd, ← hAd, hθd] at h
      change ((f x : M) * (d Y : M) * (↑(f x)⁻¹ : M))ᵀ =
        (f x : M) * (d Y : M)ᵀ * (↑(f x)⁻¹ : M)
      simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_inj] using h
    apply mem_range_orthogonalProductBlockUnits (f x) (hform x) horth (hdet x)
    exact orthogonalMatrix_toBlocks₁₁_det_pos_of_connected 1 (fun y ↦ (f y : M))
      (Units.contMDiff_val.comp hf).continuous (by simp) hform x
  · let D := (L.map f).comap q
    let : PathConnectedSpace (SO T) := pathConnectedSpace_standardSpecialOrthogonal
    let : PathConnectedSpace (SO J) := pathConnectedSpace_standardSpecialOrthogonal
    let : CompleteSpace (V₀ T × V₀ J) := FiniteDimensional.complete ℝ _
    have hq : ContMDiff I₀ Iₘ ∞ q := contMDiff_orthogonalProductBlockUnits
    have hD : D = ⊤ := by
      apply subgroup_eq_top_of_lieExp_mem (I := I₀)
      intro Y
      rw [← lieGroupExp]
      let Z := matrixGroupLieDifferential q hq Y
      have hZ : Z = Matrix.fromBlocks ((2 : ℝ) • (Y.1 : Matrix T T ℝ)) 0 0
          ((2 : ℝ) • (Y.2 : Matrix J J ℝ)) := by
        have h := matrixGroupLieDifferential_eq_compactProductBlocks q hq (MonoidHom.id Kₘ)
          contMDiff_id (fun _ ↦ rfl) Y
        dsimp only at h
        rw [homLieDifferential_id, ContinuousLinearMap.id_apply] at h
        exact h
      have hskew₁ : ((Y.1 : Matrix T T ℝ))ᵀ = -(Y.1 : Matrix T T ℝ) := by
        exact (LieAlgebra.Orthogonal.mem_so T ℝ _).mp Y.1.property
      have hskew₂ : ((Y.2 : Matrix J J ℝ))ᵀ = -(Y.2 : Matrix J J ℝ) := by
        exact (LieAlgebra.Orthogonal.mem_so J ℝ _).mp Y.2.property
      have hskew : Zᵀ = -Z := by
        simp [hZ, Matrix.fromBlocks_transpose, Matrix.transpose_smul, hskew₁, hskew₂,
          Matrix.fromBlocks_neg, smul_neg]
      have hZmem : Z ∈ 𝔬 := by
        change Z ∈ skewAdjointMatricesLieSubalgebra B
        rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
        change Zᵀ * B = B * (-Z)
        rw [hskew, hZ, indefiniteDiagonal_eq_fromBlocks]
        simp [Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
      let X := d.symm ⟨Z, hZmem⟩
      have hX : (d X : M) = Z := congrArg Subtype.val (d.apply_symm_apply ⟨Z, hZmem⟩)
      have hfix : mulAutDifferential θ hθ hθi X = X := by
        apply d.injective
        apply Subtype.ext
        change (d (mulAutDifferential θ hθ hθi X) : M) = (d X : M)
        rw [hθd, hX, hskew, neg_neg]
      obtain ⟨x, hx, hfx⟩ := hexp X
      have hxL : x ∈ L := by
        change θ (p x) = p x
        rw [hx]
        change θ.toMonoidHom (lieGroupExp (I := I') X) = _
        rw [lieGroupExp_naturality θ.toMonoidHom hθ]
        change lieGroupExp (I := I') (mulAutDifferential θ hθ hθi X) = lieGroupExp (I := I') X
        rw [hfix]
      have hqExp : (q (lieGroupExp (I := I₀) Y) : M) = NormedSpace.exp Z := by
        rw [lieGroupExp_naturality q hq, units_val_lieGroupExp]
        rfl
      change q (lieGroupExp (I := I₀) Y) ∈ L.map f
      exact ⟨x, hxL, Units.ext ((hfx.trans (congrArg NormedSpace.exp hX)).trans hqExp.symm)⟩
    rintro _ ⟨k, rfl⟩
    exact (hD.symm ▸ Subgroup.mem_top k : k ∈ D)

end Graph

end Langlands.RealCoveringGroups
