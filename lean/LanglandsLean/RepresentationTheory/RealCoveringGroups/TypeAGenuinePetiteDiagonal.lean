import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalCartanCurves
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInducingCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootParameters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation

/-! # The diagonal torus and its actual Lie algebra in the matrix group -/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold BigOperators Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "Mat" => Matrix J J ℝ
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "A" => specialLinearDiagonalCartan J
local notation "V" => (Fin n → ℝ)
local notation "Iₐ" => 𝓘(ℝ, V)
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "𝔤" j => GroupLieAlgebra (Iₗ j) G
local notation "θ" => typeAInverseTranspose («J» := J)

/-- The upper triangular Borel in the special linear group is the
inverse image of the upper triangular subgroup in the general linear group. -/
def specialLinearUpperTriangularSubgroup (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Subgroup (Matrix.SpecialLinearGroup ι ℝ) :=
  (typeAUpperTriangularSubgroup ι).comap Matrix.SpecialLinearGroup.toGL

/-- The intersection of the upper triangular Borel and its inverse
transpose is the entire diagonal Cartan. -/
theorem typeA_borelThetaIntersection_eq_diagonal :
    borelThetaIntersection θ (specialLinearUpperTriangularSubgroup J) = A := by
  ext g
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨u, hu, rfl⟩ := h₂
    have hU : (u⁻¹).val.IsUpperTriangular :=
      (specialLinearUpperTriangularSubgroup J).inv_mem hu
    have hL : ((θ u).val : Mat).IsLowerTriangular := by
      change ((u⁻¹).val : Mat)ᵀ.IsLowerTriangular
      intro i j h
      exact hU h
    have h : ((θ u).val : Mat).IsDiag := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact hL h
      · exact h₁ h
    exact ⟨_, h.diagonal_diag.symm⟩
  · rintro ⟨a, ha⟩
    have hs (v : G) (hv : v ∈ A) : v ∈ specialLinearUpperTriangularSubgroup J := by
      obtain ⟨b, hb⟩ := hv
      intro i j hij
      change v.val i j = 0
      exact (congrArg (fun m : Mat ↦ m i j) hb).trans (Matrix.diagonal_apply_ne _ hij.ne')
    refine ⟨hs g ⟨a, ha⟩, ⟨θ g, ?_, (θ).left_inv g⟩⟩
    apply hs
    obtain ⟨b, hb⟩ := (A).inv_mem (show g ∈ A from ⟨a, ha⟩)
    exact ⟨b, by change ((g⁻¹).val : Mat)ᵀ = Matrix.diagonal b; rw [hb, Matrix.diagonal_transpose]⟩

/-- In matrix coordinates the Cartan fixed subgroup is the orthogonal
subgroup of the special linear group. -/
theorem typeA_cartanFixedSubgroup_eq_orthogonal :
    cartanFixedSubgroup θ = specialLinearOrthogonalSubgroup J := by
  ext g
  change θ g = g ↔ g ∈ specialLinearOrthogonalSubgroup J
  rw [typeAInverseTranspose_fixed_iff]
  constructor
  · intro h
    exact ⟨⟨g.val, h⟩, Subtype.ext rfl⟩
  · rintro ⟨u, rfl⟩
    exact u.property

private theorem diagonal_val_eq_diagonal_diag (a : A) :
    a.val.val = Matrix.diagonal a.val.val.diag := by
  obtain ⟨x, hx⟩ := a.property
  rw [hx, Matrix.diag_diagonal]

private theorem diagonal_det_prod (a : A) :
    ∏ i, a.val.val i i = 1 := by
  change (∏ i, a.val.val.diag i) = 1
  rw [← Matrix.det_diagonal, ← diagonal_val_eq_diagonal_diag a]
  exact a.val.property

private theorem diagonal_coord_ne_zero (a : A) (i : J) :
    a.val.val i i ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp ((diagonal_det_prod a).trans_ne one_ne_zero)) i (Finset.mem_univ i)

private def diagonalFromUnitsCoordinates (u : Vˣ) : J → ℝ :=
  Fin.lastCases (∏ i, ((u⁻¹ : Vˣ) : V) i) (u : V)

private def diagonalFromUnits (u : Vˣ) : A :=
  ⟨⟨Matrix.diagonal (diagonalFromUnitsCoordinates u), by
      rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
      simp only [diagonalFromUnitsCoordinates, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      exact congrFun (show (u : V) * ((u⁻¹ : Vˣ) : V) = 1 from u.val_inv) i⟩,
    ⟨diagonalFromUnitsCoordinates u, rfl⟩⟩

/-- The entries preceding the last diagonal entry give the diagonal
Cartan as the unit group of the product algebra of real coordinates. -/
def typeADiagonalUnitsEquiv : A ≃* Vˣ where
  toFun a :=
    ⟨fun i ↦ a.val.val i.castSucc i.castSucc, fun i ↦ (a.val.val i.castSucc i.castSucc)⁻¹,
      funext fun i ↦ mul_inv_cancel₀ (diagonal_coord_ne_zero a i.castSucc),
      funext fun i ↦ inv_mul_cancel₀ (diagonal_coord_ne_zero a i.castSucc)⟩
  invFun := diagonalFromUnits
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    let u : Vˣ :=
      ⟨fun i ↦ a.val.val i.castSucc i.castSucc, fun i ↦ (a.val.val i.castSucc i.castSucc)⁻¹,
        funext fun i ↦ mul_inv_cancel₀ (diagonal_coord_ne_zero a i.castSucc),
        funext fun i ↦ inv_mul_cancel₀ (diagonal_coord_ne_zero a i.castSucc)⟩
    change Matrix.diagonal (diagonalFromUnitsCoordinates u) = a.val.val
    refine (congrArg Matrix.diagonal ?_).trans (diagonal_val_eq_diagonal_diag a).symm
    funext i
    induction i using Fin.lastCases with
    | cast i => simp [diagonalFromUnitsCoordinates, u]
    | last =>
      rw [diagonalFromUnitsCoordinates, Fin.lastCases_last]
      change (∏ i : Fin n, (a.val.val i.castSucc i.castSucc)⁻¹) = a.val.val (Fin.last n) (Fin.last n)
      rw [Finset.prod_inv_distrib]
      have h := diagonal_det_prod a
      rw [Fin.prod_univ_castSucc] at h
      exact inv_eq_of_mul_eq_one_right h
  right_inv u := by
    apply Units.ext
    funext i
    change (Matrix.diagonal (diagonalFromUnitsCoordinates u)) i.castSucc i.castSucc = (u : V) i
    simp [diagonalFromUnitsCoordinates]
  map_mul' a b := by
    apply Units.ext
    funext i
    change (a.val.val * b.val.val) i.castSucc i.castSucc =
      a.val.val i.castSucc i.castSucc * b.val.val i.castSucc i.castSucc
    rw [diagonal_val_eq_diagonal_diag a, diagonal_val_eq_diagonal_diag b, Matrix.diagonal_mul_diagonal]
    simp

local notation "uA" => typeADiagonalUnitsEquiv (n := n)

private theorem smooth_diagonal_entryCoordinates (j : J) :
    ContMDiff (Iₗ j) Iₐ ∞ (fun g : G ↦ fun i : Fin n ↦ g.val i.castSucc i.castSucc) := by
  apply contMDiff_pi_space.mpr
  intro i
  exact contMDiff_specialLinearCofactor_entry j _ _

private theorem smooth_diagonalFromUnits (j : J) :
    ContMDiff Iₐ (Iₗ j) ∞ (fun u : Vˣ ↦ (((uA).symm u : A) : G)) := by
  have hval : ContMDiff Iₐ Iₐ ∞ (Units.val : Vˣ → V) :=
    Units.contMDiff_val
  have heval (i : Fin n) : ContMDiff Iₐ 𝓘(ℝ, ℝ) ∞ (fun v : V ↦ v i) :=
    (contDiff_apply ℝ ℝ i).contMDiff
  have hinv : ContMDiff Iₐ Iₐ ∞ (fun u : Vˣ ↦ u⁻¹) :=
    contMDiff_inv Iₐ ∞
  apply contMDiff_into_specialLinearCofactor_of_entries
  intro a b
  change ContMDiff Iₐ 𝓘(ℝ, ℝ) ∞
    (fun u : Vˣ ↦ (Matrix.diagonal (diagonalFromUnitsCoordinates u)) a b)
  by_cases h : a = b
  · subst b
    simp only [Matrix.diagonal_apply_eq]
    induction a using Fin.lastCases with
    | cast i =>
      simpa only [diagonalFromUnitsCoordinates, Fin.lastCases_castSucc, Function.comp_def] using
        (heval i).comp hval
    | last =>
      simp only [diagonalFromUnitsCoordinates, Fin.lastCases_last]
      exact contMDiff_finsetProd (t := Finset.univ) fun i _ ↦
        (heval i).comp (hval.comp hinv)
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact contMDiff_const

/-- The unit coordinates have the original topology of the diagonal
Cartan as a subgroup of the matrix group. -/
def typeADiagonalUnitsHomeomorph : A ≃ₜ Vˣ := by
  let j : J := Fin.last n
  refine ⟨(uA).toEquiv, ?_, ?_⟩
  · apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    exact (smooth_diagonal_entryCoordinates (n := n) j).continuous.comp continuous_subtype_val
  · exact (smooth_diagonalFromUnits (n := n) j).continuous.subtype_mk _

local notation "hA" => typeADiagonalUnitsHomeomorph (n := n)

/-- The diagonal Cartan carries the chart obtained from its unit coordinates. -/
@[instance_reducible]
def typeADiagonalChartedSpace : ChartedSpace V A :=
  localHomeomorphPullbackChartedSpace (hA).isLocalHomeomorph

local instance : ChartedSpace V A := typeADiagonalChartedSpace (n := n)

/-- The unit coordinates give the Lie group structure on the actual torus. -/
theorem typeADiagonalLieGroup : LieGroup Iₐ ∞ A :=
  localHomeomorphPullback_lieGroup (uA).toMonoidHom (hA).isLocalHomeomorph

local instance : LieGroup Iₐ ∞ A := typeADiagonalLieGroup

/-- The inclusion of the diagonal torus in the special linear group is
smooth in its unit coordinates. -/
theorem contMDiff_typeADiagonal_subtype (j : J) : ContMDiff Iₐ (Iₗ j) ∞ (A).subtype := by
  have h : ContMDiff Iₐ Iₐ ∞ (uA : A → Vˣ) :=
    (localHomeomorphPullback_isLocalDiffeomorph (hA).isLocalHomeomorph).contMDiff
  have he : ((fun u : Vˣ ↦ (((uA).symm u : A) : G)) ∘ (uA : A → Vˣ)) =
      ((A).subtype : A → G) :=
    funext fun x ↦ congrArg Subtype.val ((uA).symm_apply_apply x)
  rw [← he]
  exact (smooth_diagonalFromUnits (n := n) j).comp h

local instance (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- The orbit of the identity in the diagonal torus has Lie algebra
equal to the trace-zero diagonal Cartan in the original ambient tangent
coordinates. -/
theorem isSubgroupLieAlgebra_typeADiagonal (j : J)
    (D : (𝔤 j) ≃ₗ⁅ℝ⁆ SpecialLinear.sl J ℝ)
    (hD : ∀ X : 𝔤 j, (D X : Mat) =
      ((show S j from X) : Mat) - ((show S j from X) : Mat).trace • Matrix.single j j 1) :
    IsSubgroupLieAlgebra (I := Iₗ j) (IS := Iₐ) A (typeADiagonalCartanIn D) := by
  letI : CompleteSpace ↥(S j) := FiniteDimensional.complete ℝ _
  letI : CompleteSpace V := FiniteDimensional.complete ℝ _
  let f (g : G) (i : Fin n) := g.val i.castSucc i.castSucc
  have hf := smooth_diagonal_entryCoordinates (n := n) j
  have hloc : IsLocalDiffeomorph Iₐ Iₐ ∞ (uA : A → Vˣ) :=
    localHomeomorphPullback_isLocalDiffeomorph (hA).isLocalHomeomorph
  have hsub := contMDiff_typeADiagonal_subtype (n := n) j
  refine ⟨hsub, ?_, ?_⟩
  · intro X Y hXY
    have hcomp : f ∘ (A).subtype = (Units.val : Vˣ → V) ∘ uA := rfl
    have h₁ := mfderiv_comp_apply_of_eq (f := (A).subtype) (g := f) (x := (1 : A))
      (hf.mdifferentiableAt (by simp)) (hsub.mdifferentiableAt (by simp)) (A).subtype.map_one X
    have h₂ := mfderiv_comp_apply_of_eq (f := (A).subtype) (g := f) (x := (1 : A))
      (hf.mdifferentiableAt (by simp)) (hsub.mdifferentiableAt (by simp)) (A).subtype.map_one Y
    change mfderiv Iₐ (Iₗ j) (A).subtype 1 X = mfderiv Iₐ (Iₗ j) (A).subtype 1 Y at hXY
    have he := h₁.trans ((congrArg (mfderiv (Iₗ j) Iₐ f 1) hXY).trans h₂.symm)
    rw [hcomp, mfderiv_comp _ ((Units.contMDiff_val (𝕜 := ℝ) (R := V) (n := ∞)).mdifferentiableAt (by simp))
      (hloc.contMDiff.mdifferentiableAt (by simp)), (uA).map_one] at he
    change mfderiv Iₐ Iₐ (Units.val : Vˣ → V) 1 (mfderiv Iₐ Iₐ uA 1 X) =
      mfderiv Iₐ Iₐ (Units.val : Vˣ → V) 1 (mfderiv Iₐ Iₐ uA 1 Y) at he
    rw [← LieGroups.units_lieAlgebraModelEquiv_eq_mfderiv_val] at he
    exact ((hloc 1).mfderivToContinuousLinearEquiv (by simp)).injective
      ((LieGroups.lieAlgebraModelEquiv (I := Iₐ) («G» := Vˣ)).injective he)
  · ext X
    change (∃ Y : GroupLieAlgebra Iₐ A, mfderiv Iₐ (Iₗ j) (A).subtype 1 Y = X) ↔
      X ∈ typeADiagonalCartanIn D
    rw [typeADiagonalCartanIn_mem_iff_diagonalCurve j D hD]
    constructor
    · rintro ⟨Y, rfl⟩
      let c (t : ℝ) := lieGroupExp (I := Iₐ) («G» := A) (t • Y)
      have h₀ : c 0 = 1 := by simp [c, lieGroupExp_zero]
      have hc : ContMDiff 𝓘(ℝ, ℝ) Iₐ ∞ c := contMDiff_lieGroupExp_smul (I := Iₐ) Y
      refine ⟨(A).subtype ∘ c, hsub.comp hc, by simp [h₀], fun t ↦ (c t).property, ?_⟩
      have H := mfderiv_comp_apply_of_eq (f := c) (g := (A).subtype) (x := (0 : ℝ))
        (hsub.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) h₀ (1 : ℝ)
      have Hd : mfderiv 𝓘(ℝ, ℝ) Iₐ c 0 (1 : ℝ) = Y := mfderiv_lieGroupExp_smul_zero Y
      rw [Hd] at H
      exact H
    · rintro ⟨c, hc, h₀, hmem, hX⟩
      let b (t : ℝ) : A := ⟨c t, hmem t⟩
      have hbU : ContMDiff 𝓘(ℝ, ℝ) Iₐ ∞ ((uA : A → Vˣ) ∘ b) := by
        apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
        exact hf.comp hc
      have hb (t : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) Iₐ ∞ b t := by
        apply (contMDiffAt_into_pullback («V» := V) (hA).isLocalHomeomorph).mpr
        exact ⟨(hc.continuous.subtype_mk _).continuousAt, hbU.contMDiffAt⟩
      have hb₀ : b 0 = 1 := Subtype.ext h₀
      refine ⟨mfderiv 𝓘(ℝ, ℝ) Iₐ b 0 (1 : ℝ), ?_⟩
      have H := mfderiv_comp_apply_of_eq (f := b) (g := (A).subtype) (x := (0 : ℝ))
        (hsub.mdifferentiableAt (by simp)) ((hb 0).mdifferentiableAt (by simp)) hb₀ (1 : ℝ)
      exact H.symm.trans hX

end Langlands.RealCoveringGroups
