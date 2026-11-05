import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanLieComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The zero adjoint weight of the original split torus

For each component under the Cartan involution, a common complex eigenbasis
of the torus Lie algebra and the component gives a family of diagonal
exponentials containing the square real torus points. Geometric maximality
puts the exponential line of the component in the original torus.

## Knowledge base

The home entry is `unitary_shimura.algebraic_cartan_lie_comparison`.
-/

open Module AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori TauCeti Opposite
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A real-linear family in the complex span of commuting symmetric operators
has a common diagonal basis with real-linear diagonal entries. -/
private theorem exists_basis_toMatrix_diagonal_of_mem_span
    {V W J : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (F : V →ₗ[ℝ] Module.End ℂ W) (T : J → Module.End ℂ W)
    (hsymm : ∀ j, (T j).IsSymmetric)
    (hcomm : Pairwise (fun j k ↦ Commute (T j) (T k)))
    (hspan : ∀ v, F v ∈ Submodule.span ℂ (Set.range T)) :
    ∃ (b : Basis (Fin (finrank ℂ W)) ℂ W)
      (w : Fin (finrank ℂ W) → (V →ₗ[ℝ] ℂ)),
      ∀ v, (F v).toMatrix b b = Matrix.diagonal (fun i ↦ w i v) := by
  classical
  have hd := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
    (T := T) hsymm hcomm
  let A (χ : J → ℂ) : Submodule ℂ W := ⨅ j, Module.End.eigenspace (T j) (χ j)
  let g (χ : J → ℂ) := Module.Free.chooseBasis ℂ (A χ)
  let a := hd.collectedBasis g
  let e := a.indexEquiv (stdOrthonormalBasis ℂ W).toBasis
  let b := a.reindex e
  let w (i : Fin (finrank ℂ W)) : V →ₗ[ℝ] ℂ :=
    ((b.coord i).comp (LinearMap.applyₗ (R := ℂ) (b i))).restrictScalars ℝ ∘ₗ F
  refine ⟨b, w, fun v ↦ ?_⟩
  ext i j
  have hmem : a (e.symm j) ∈ A (e.symm j).1 := hd.collectedBasis_mem g _
  have heig (k : J) : T k (b j) = (e.symm j).1 k • b j := by
    rw [Module.Basis.reindex_apply]
    exact Module.End.mem_eigenspace_iff.mp
      ((Submodule.mem_iInf (fun t ↦ Module.End.eigenspace (T t) ((e.symm j).1 t))).mp hmem k)
  by_cases hij : i = j
  · subst i
    rw [Matrix.diagonal_apply_eq, LinearMap.toMatrix_apply]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hij, LinearMap.toMatrix_apply]
    let l : Module.End ℂ W →ₗ[ℂ] ℂ := (b.coord i).comp (LinearMap.applyₗ (R := ℂ) (b j))
    change F v ∈ LinearMap.ker l
    apply Submodule.span_le.mpr _ (hspan v)
    rintro _ ⟨k, rfl⟩
    change b.repr (T k (b j)) i = 0
    rw [heig, map_smul]
    simp [Module.Basis.repr_self, Ne.symm hij]

/-- A real-linear family in the complex span of commuting Hermitian
matrices is conjugate by one invertible matrix to a diagonal family. -/
private theorem exists_conj_eq_diagonal_of_mem_span_hermitian
    {V J : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (F : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) (T : J → Matrix (Fin n) (Fin n) ℂ)
    (hsymm : ∀ j, (T j).IsHermitian) (hcomm : Pairwise (fun j k ↦ Commute (T j) (T k)))
    (hspan : ∀ v, F v ∈ Submodule.span ℂ (Set.range T)) :
    ∃ (Q : (Matrix (Fin n) (Fin n) ℂ)ˣ) (w : Fin n → (V →ₗ[ℝ] ℂ)),
      ∀ v, (Q : Matrix (Fin n) (Fin n) ℂ) * F v * (↑(Q⁻¹) : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (fun j ↦ w j v) := by
  let W := EuclideanSpace ℂ (Fin n)
  let b₀ := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let a : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ W := Matrix.toLinAlgEquiv b₀
  let F' := a.toLinearMap.restrictScalars ℝ ∘ₗ F
  have heq (A : Matrix (Fin n) (Fin n) ℂ) : a A = A.toEuclideanLin := by
    change Matrix.toLin b₀ b₀ A = _
    exact DFunLike.congr_fun (Matrix.toLpLin_eq_toLin (R := ℂ) (m := Fin n) (n := Fin n) 2 2).symm A
  have hs (j : J) : (a (T j)).IsSymmetric := by
    rw [heq]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (hsymm j)
  have hc : Pairwise (fun j k ↦ Commute (a (T j)) (a (T k))) :=
    fun j k hjk ↦ (hcomm hjk).map a
  have hspan' (v : V) : F' v ∈ Submodule.span ℂ (Set.range (fun j ↦ a (T j))) := by
    have h := Submodule.mem_map_of_mem (f := a.toLinearMap) (hspan v)
    rw [Submodule.map_span, ← Set.range_comp] at h
    exact h
  let P (r : ℕ) : Prop := ∃ (b : Basis (Fin r) ℂ W) (w : Fin r → (V →ₗ[ℝ] ℂ)),
    ∀ v, (F' v).toMatrix b b = Matrix.diagonal (fun j ↦ w j v)
  have hr : finrank ℂ W = n := finrank_euclideanSpace_fin
  have hd' : P (finrank ℂ W) :=
    exists_basis_toMatrix_diagonal_of_mem_span F' (fun j ↦ a (T j)) hs hc hspan'
  have hd : P n := hr ▸ hd'
  obtain ⟨b, w, hd⟩ := hd
  let Q : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨b.toMatrix b₀, b₀.toMatrix b, b.toMatrix_mul_toMatrix_flip b₀, b₀.toMatrix_mul_toMatrix_flip b⟩
  refine ⟨Q, w, fun v ↦ ?_⟩
  change b.toMatrix b₀ * F v * b₀.toMatrix b = _
  have hv : (F' v).toMatrix b₀ b₀ = F v := LinearMap.toMatrix_toLin b₀ b₀ _
  rw [← hv, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  exact hd v

local notation "RR" => CommRingCat.of ℝ
local notation "SS" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance zeroWeightOver (Y : Grp (Over (Spec RR))) : Y.X.left.Over (Spec RR) := ⟨Y.X.hom⟩
local instance zeroWeightGroup (Y : Grp (Over (Spec RR))) :
    GrpObj (Y.X.left.asOver (Spec RR)) := Y.grp
local instance zeroWeightTopology (Y : Grp (Over (Spec RR))) :
    TopologicalSpace (SS ⟶ Y.X) := realPointsTopology Y.X.left
local instance zeroWeightSmooth (Y : Grp (Over (Spec RR))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec RR) := h
local instance zeroWeightCharts (Y : Grp (Over (Spec RR))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (SS ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance zeroWeightLieGroup (Y : Grp (Over (Spec RR))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (SS ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance zeroWeightT2 (Y : Grp (Over (Spec RR))) [IsAffine Y.X.left] :
    T2Space (SS ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance zeroWeightMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

local notation "Tangent" Y:arg => GroupLieAlgebra (Chart Y) (SS ⟶ Grp.X Y)

private theorem isHermitian_complex_of_transpose_eq {n : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : A₀ᵀ = A₀) : ((algebraMap ℝ ℂ).mapMatrix A₀).IsHermitian := by
  change ((algebraMap ℝ ℂ).mapMatrix A₀)ᴴ = _
  ext i j
  change star (Complex.ofReal (A₀ j i)) = Complex.ofReal (A₀ i j)
  rw [Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun₂ h i j)

section MatrixComponent

variable {G : Grp (Over (Spec RR))} [IsAffine G.X.left] [Smooth G.X.hom]
variable (P : Subobject G)
local notation "ATorus" => (P : Grp (Over (Spec RR)))
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "MC" => Matrix (Fin n) (Fin n) ℂ

local instance : CompleteSpace M := FiniteDimensional.complete ℝ M
local instance : CompleteSpace MC := FiniteDimensional.complete ℂ MC
local instance : ChartedSpace M Mˣ := Units.instChartedSpace

set_option backward.isDefEq.respectTransparency false in
private theorem exp_line_mem_of_cartan_component
    [IsAffine (Subobject.underlying.obj P).X.left] [Smooth (Subobject.underlying.obj P).X.hom]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ ATorus)
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) [IsClosedImmersion f.hom.hom.left] (S₀ : Mˣ)
    (r : (SS ⟶ G.X) →* Mˣ) (hr : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ r)
    (hr₀ : ∀ p, r p = S₀ * GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ f.hom.hom) * S₀⁻¹)
    (j : (SS ⟶ (ATorus).X) →* (SS ⟶ G.X))
    (hj : ContMDiff (Chart ATorus) (Chart G) ∞ j) (hj₀ : ∀ p, j p = p ≫ P.arrow.hom.hom)
    (X : Tangent G) (c : ℂ) (hc : c ≠ 0)
    (hmat :
      let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom r hr)
      let dj := LieGroups.homLieHom j hj
      (∀ v, (d (dj v))ᵀ = d (dj v)) ∧
      (∀ v u, Commute (d (dj v)) (d (dj u))) ∧
      (∀ v, Commute (d (dj v)) (d X)) ∧
      (c • (algebraMap ℝ ℂ).mapMatrix (d X)).IsHermitian) (t : ℝ) :
    lieGroupExp (I := Chart G) (t • X) ∈ subgroupSchemePoints G P SS := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom r hr)
  let dj := LieGroups.homLieHom j hj
  let cmap : M →+* MC := (algebraMap ℝ ℂ).mapMatrix
  let cmapLinear : M →ₗ[ℝ] MC := (Algebra.ofId ℝ ℂ).toLinearMap.mapMatrix
  let E := Tangent ATorus × ℝ
  let F : E →ₗ[ℝ] MC :=
    cmapLinear.comp (((d.toLinearMap.comp dj.toLinearMap).comp (LinearMap.fst ℝ (Tangent ATorus) ℝ)) +
      (LinearMap.snd ℝ (Tangent ATorus) ℝ).smulRight (d X))
  have hF (v : E) : F v = cmap (d (dj v.1 + v.2 • X)) := by
    change cmap (d (dj v.1) + v.2 • d X) = _
    rw [map_add d, map_smul d]
  let T : Option (Tangent ATorus) → MC
    | none => c • cmap (d X)
    | some v => cmap (d (dj v))
  obtain ⟨hAsymm, hAcomm, hXcomm, hXsymm⟩ := hmat
  have hs (v : Option (Tangent ATorus)) : (T v).IsHermitian := by
    cases v with
    | none => exact hXsymm
    | some a => exact isHermitian_complex_of_transpose_eq (d (dj a)) (hAsymm a)
  have hcomm : Pairwise (fun v u ↦ Commute (T v) (T u)) := by
    intro v u _
    cases v with
    | none =>
      cases u with
      | none => exact Commute.refl _
      | some a => exact ((hXcomm a).map cmap).symm.smul_left c
    | some a =>
      cases u with
      | none => exact ((hXcomm a).map cmap).smul_right c
      | some b => exact (hAcomm a b).map cmap
  have hspan (v : E) : F v ∈ Submodule.span ℂ (Set.range T) := by
    let L := Submodule.span ℂ (Set.range T)
    have ha : cmap (d (dj v.1)) ∈ L := Submodule.subset_span ⟨some v.1, rfl⟩
    have hx₀ : c • cmap (d X) ∈ L := Submodule.subset_span ⟨none, rfl⟩
    have hx := L.smul_mem c⁻¹ hx₀
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hx
    change cmapLinear (d (dj v.1) + v.2 • d X) ∈ L
    rw [map_add, map_smul]
    exact L.add_mem ha (L.smul_mem (v.2 : ℂ) hx)
  obtain ⟨Q, w, hw⟩ := exists_conj_eq_diagonal_of_mem_span_hermitian F T hs hcomm hspan
  let u : MCˣ := Q * Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) S₀
  obtain ⟨i, hi, hiPoint⟩ := exists_closedImmersion_complexifiedMatrixRepresentation_conj f u
  let : IsClosedImmersion i.hom.hom.left := hi
  let g (v : E) := lieGroupExp (I := Chart G) (dj v.1 + v.2 • X)
  have hι : Continuous cmap := cmapLinear.continuous_of_finiteDimensional
  have hg (v : E) :
      (GeneralLinear.schemePointsMulEquiv n ℂ
        (pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ g v) ≫ i.hom.hom) : MC) =
          Matrix.diagonal (fun a ↦ Complex.exp (w a v)) := by
    have hrExp : (r (g v) : M) = NormedSpace.exp (d (dj v.1 + v.2 • X)) := by
      change (r (lieGroupExp (I := Chart G) (dj v.1 + v.2 • X)) : M) = _
      rw [lieGroupExp_naturality r hr, units_val_lieGroupExp]
      rfl
    have hp := hiPoint (g v)
    have hp' : GeneralLinear.schemePointsMulEquiv n ℂ
        (pointOfComplexification G.X (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ g v) ≫ i.hom.hom) =
        Q * Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) (r (g v)) * Q⁻¹ := by
      rw [hp, hr₀]
      simp only [map_mul, map_inv]
      dsimp only [u]
      rw [mul_inv_rev]
      group
    rw [hp']
    change (Q : MC) * cmap (r (g v) : M) * (↑(Q⁻¹) : MC) = _
    rw [hrExp, NormedSpace.map_exp cmap hι, ← NormedSpace.exp_units_conj Q, ← hF, hw,
      Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hsq (p : SS ⟶ (ATorus).X) : ∃ v : E, (p ^ 2) ≫ P.arrow.hom.hom = g v := by
    let : Smooth ((ATorus).X.left ↘ Spec RR) :=
      inferInstanceAs (Smooth (Subobject.underlying.obj P).X.hom)
    obtain ⟨v, hv⟩ := square_eq_torus_lieGroupExp hT p
    refine ⟨(v, 0), ?_⟩
    rw [← hj₀, hv, lieGroupExp_naturality j hj]
    change lieGroupExp (I := Chart G) (dj v) = lieGroupExp (I := Chart G) (dj v + (0 : ℝ) • X)
    simp only [zero_smul, add_zero]
  have hp := mem_realTorus_of_diagonalExponential G P hP hT i w g hg hsq (0, t)
  change lieGroupExp (I := Chart G) (dj 0 + t • X) ∈ _ at hp
  simpa only [map_zero, zero_add] using hp

end MatrixComponent

section OriginalGroup

variable {G : Grp (Over (Spec RR))} [IsAffine G.X.left] [Smooth G.X.hom]
variable (P : Subobject G)
local notation "ATorus" => (P : Grp (Over (Spec RR)))

set_option backward.isDefEq.respectTransparency false in
private theorem mem_range_torusDifferential_of_exp_line
    [IsAffine (Subobject.underlying.obj P).X.left] [Smooth (Subobject.underlying.obj P).X.hom]
    (hP : IsClosedSubgroupScheme G P)
    (X : Tangent G)
    (hline : ∀ t : ℝ, lieGroupExp (I := Chart G) (t • X) ∈ subgroupSchemePoints G P SS) :
    let j : (SS ⟶ (ATorus).X) →* (SS ⟶ G.X) :=
      ((yonedaGrp.map P.arrow).app (op SS)).hom
    X ∈ (LieGroups.homLieDifferential (I := Chart ATorus) (J := Chart G) j).toLinearMap.range := by
  let k := P.arrow.hom.hom.left
  let : k.IsOver (Spec RR) := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (k.asOver (Spec RR)) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let : IsClosedImmersion k := hP
  let j : (SS ⟶ (ATorus).X) →* (SS ⟶ G.X) := realPointsMap k
  change X ∈ (LieGroups.homLieDifferential (I := Chart ATorus) (J := Chart G) j).toLinearMap.range
  obtain ⟨he, hj, hd⟩ := realPointsMap_smoothClosedEmbedding (ATorus).X.left k
  change Topology.IsClosedEmbedding j at he
  change ContMDiff (Chart ATorus) (Chart G) ∞ j at hj
  change ∀ p : SS ⟶ (ATorus).X,
    Function.Injective (mfderiv (Chart ATorus) (Chart G) j p) at hd
  let curve : ℝ → (SS ⟶ G.X) := fun t ↦ lieGroupExp (I := Chart G) (t • X)
  have hfactor (t : ℝ) : ∃ a : SS ⟶ (ATorus).X, j a = curve t :=
    (mem_subgroupSchemePoints_iff G P SS (curve t)).mp (hline t)
  choose a ha using hfactor
  have hcurve0 : curve 0 = 1 := by
    change lieGroupExp (I := Chart G) ((0 : ℝ) • X) = _
    rw [zero_smul, lieGroupExp_zero]
  have ha0 : a 0 = 1 := he.isEmbedding.injective (by
    rw [ha, hcurve0, map_one])
  have hcomp : (j : (SS ⟶ (ATorus).X) → (SS ⟶ G.X)) ∘ a = curve := funext ha
  have hs : ContMDiff 𝓘(ℝ, ℝ) (Chart G) ∞ curve := contMDiff_lieGroupExp_smul X
  have hac : Continuous a := by
    apply he.isEmbedding.continuous_iff.mpr
    rw [hcomp]
    exact hs.continuous
  have has : ContMDiffAt 𝓘(ℝ, ℝ) (Chart ATorus) ∞ a 0 := by
    apply contMDiffAt_of_comp_of_injective_mfderiv (I := Chart ATorus) (J := Chart G)
      (K := 𝓘(ℝ, ℝ)) (f := j)
    · exact hj.contMDiffAt
    · exact hd (a 0)
    · exact hac.continuousAt
    · rw [hcomp]
      exact hs.contMDiffAt
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (Chart ATorus) a 0 (1 : ℝ), ?_⟩
  have h := mfderiv_comp_apply_of_eq (x := (0 : ℝ))
    (hj.mdifferentiableAt (x := (1 : SS ⟶ (ATorus).X)) (by simp))
    (has.mdifferentiableAt (by simp)) ha0 (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) (Chart G) (j ∘ a) 0 1 =
    mfderiv (Chart ATorus) (Chart G) j 1 (mfderiv 𝓘(ℝ, ℝ) (Chart ATorus) a 0 1) at h
  have hcurved : mfderiv 𝓘(ℝ, ℝ) (Chart G) curve 0 (1 : ℝ) = X :=
    mfderiv_lieGroupExp_smul_zero X
  rw [hcomp, hcurved] at h
  exact h.symm

private theorem isHermitian_I_smul_complex_of_transpose_eq_neg {n : ℕ}
    (ATorus₀ : Matrix (Fin n) (Fin n) ℝ) (h : ATorus₀ᵀ = -ATorus₀) :
    (Complex.I • (algebraMap ℝ ℂ).mapMatrix ATorus₀).IsHermitian := by
  change (Complex.I • (algebraMap ℝ ℂ).mapMatrix ATorus₀)ᴴ = _
  ext i j
  change star (Complex.I * Complex.ofReal (ATorus₀ j i)) = Complex.I * Complex.ofReal (ATorus₀ i j)
  have h' : ATorus₀ j i = -ATorus₀ i j := congrFun₂ h i j
  rw [h', Complex.ofReal_neg, Complex.star_def, map_mul,
    Complex.conj_I, map_neg, Complex.conj_ofReal, neg_mul_neg]

set_option backward.isDefEq.respectTransparency false in
/-- In the original smooth geometrically connected affine real group with
its Cartan involution, the differential image of the original geometrically
maximal split torus is the zero Lie weight space.

Blueprint: unitary_shimura.algebraic_cartan_lie_comparison
-/
theorem mem_range_torusDifferential_iff_lieBracket_zero_of_geometricMaximality
    [GeometricallyConnected (G.X.left ↘ Spec RR)]
    (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ ATorus)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (SS ⟶ G.X))
    (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (SS ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P SS)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (X : Tangent G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (ATorus).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (ATorus).X.hom := hT.smooth
    let j : (SS ⟶ (ATorus).X) →* (SS ⟶ G.X) :=
      ((yonedaGrp.map P.arrow).app (op SS)).hom
    let dj := LieGroups.homLieDifferential (I := Chart ATorus) (J := Chart G) j
    X ∈ dj.toLinearMap.range ↔ ∀ v : Tangent ATorus, ⁅dj v, X⁆ = 0 := by
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (ATorus).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (ATorus).X.hom := hT.smooth
  let : IsAlgebraicGroup G.X.left (Spec RR) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let k := P.arrow.hom.hom.left
  let : k.IsOver (Spec RR) := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (k.asOver (Spec RR)) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let j : (SS ⟶ (ATorus).X) →* (SS ⟶ G.X) := realPointsMap k
  let hj : ContMDiff (Chart ATorus) (Chart G) ∞ j :=
    contMDiff_realPointsMap (ATorus).X.left k
  let dj := LieGroups.homLieHom j hj
  have hj₀ (p : SS ⟶ (ATorus).X) : j p = p ≫ P.arrow.hom.hom := rfl
  change X ∈ dj.toLinearMap.range ↔ ∀ v : Tangent ATorus, ⁅dj v, X⁆ = 0
  have hab (v u : Tangent ATorus) : ⁅dj v, dj u⁆ = 0 := by
    have hfixed (a : SS ⟶ (ATorus).X) : LieGroups.lieAdjoint (I := Chart G) (j a) (dj u) = dj u := by
      have hconj : (MulAut.conj a).toMonoidHom = MonoidHom.id (SS ⟶ (ATorus).X) := by
        apply MonoidHom.ext
        intro b
        change a * b * a⁻¹ = b
        rw [Langlands.Tori.realPoints_mul_comm ATorus hT a b, mul_inv_cancel_right]
      have hAd : LieGroups.lieAdjoint (I := Chart ATorus) a u = u := by
        simp only [LieGroups.lieAdjoint, hconj, LieGroups.homLieDifferential_id,
          ContinuousLinearMap.id_apply]
      have h := LieGroups.homLieDifferential_adjoint (I := Chart ATorus) (J := Chart G) j hj a u
      rw [hAd] at h
      exact h.symm
    exact (lieAdjoint_fixed_iff_lieBracket_zero G.X.left (ATorus).X.left k hT (dj u)).mp hfixed v
  refine ⟨?_, ?_⟩
  · rintro ⟨v, rfl⟩ u
    exact hab u v
  intro hX
  let kθ := ϑ.hom.hom.left
  let : kθ.IsOver (Spec RR) := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (kθ.asOver (Spec RR)) := inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    rw [show (θ : (SS ⟶ G.X) → (SS ⟶ G.X)) = realPointsMap kθ from funext hθ]
    exact contMDiff_realPointsMap G.X.left kθ
  have hinv : Function.Involutive θ := by
    intro x
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm := by
    rw [show (θ.symm : (SS ⟶ G.X) → (SS ⟶ G.X)) = θ from funext (fun x ↦
      θ.injective ((θ.apply_symm_apply x).trans (hinv x).symm))]
    exact hs
  let dθ := mulAutDifferential θ hs hsi
  have hdθ (v : Tangent G) : dθ (dθ v) = v := mfderiv_one_involutive θ hs hinv v
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hinvA := (cartanInvolution_inverts_splitCartan G P hP.1 hT ϑ hϑ θ hθ B hA).1
  have hθj (a : SS ⟶ (ATorus).X) : θ (j a) = (j a)⁻¹ := by
    rw [hj₀, hθ, Category.assoc, hinvA, GrpObj.comp_inv]
  have hθdj (v : Tangent ATorus) : dθ (dj v) = -dj v :=
    mfderiv_one_negates_image_of_inverts j hj θ hs hθj v
  have hDX (v : Tangent ATorus) : ⁅dj v, dθ X⁆ = 0 := by
    have h := congrArg dθ (hX v)
    rw [map_zero, dθ.map_lie, hθdj, neg_lie, neg_eq_zero] at h
    exact h
  let Xp := (1 / 2 : ℝ) • (X + dθ X)
  let Xm := (1 / 2 : ℝ) • (X - dθ X)
  have hsum : Xp + Xm = X := by
    change (1 / 2 : ℝ) • (X + dθ X) + (1 / 2 : ℝ) • (X - dθ X) = X
    have h : (X + dθ X) + (X - dθ X) = (2 : ℝ) • X := by rw [two_smul]; abel
    rw [← smul_add, h, smul_smul]
    norm_num
  have hXp : dθ Xp = Xp := by
    change dθ ((1 / 2 : ℝ) • (X + dθ X)) = (1 / 2 : ℝ) • (X + dθ X)
    rw [map_smul, map_add, hdθ, add_comm (dθ X)]
  have hXm : dθ Xm = -Xm := by
    change dθ ((1 / 2 : ℝ) • (X - dθ X)) = -((1 / 2 : ℝ) • (X - dθ X))
    rw [map_smul, map_sub, hdθ, ← smul_neg, neg_sub]
  have hXpcomm (v : Tangent ATorus) : ⁅dj v, Xp⁆ = 0 := by
    simp only [Xp, lie_smul, lie_add, hX v, hDX, add_zero, smul_zero]
  have hXmcomm (v : Tangent ATorus) : ⁅dj v, Xm⁆ = 0 := by
    simp only [Xm, lie_smul, lie_sub, hX v, hDX, sub_self, smul_zero]
  have hsep := compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
    (isDomain_complexification_of_geometricallyConnected G.X.left)
  obtain ⟨n, f, S₀, hf, hcont, _, hInv⟩ :=
    exists_faithful_cartanMatrix_of_compact_realForm_of_separates G.X.left ϑ hc hsep
  let : IsClosedImmersion f.hom.hom.left := hf
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : ChartedSpace M Mˣ := Units.instChartedSpace
  let r : (SS ⟶ G.X) →* Mˣ :=
    (MulAut.conj S₀).toMonoidHom.comp (generalLinearRealPointHom G.X.left n f)
  have hr : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r hcont
  have hr₀ (p : SS ⟶ G.X) :
      r p = S₀ * GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ f.hom.hom) * S₀⁻¹ := rfl
  have hrθ (p : SS ⟶ G.X) : (r (θ p) : M) = (↑((r p)⁻¹) : M)ᵀ := by
    rw [hθ]
    exact hInv p
  let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp (LieGroups.homLieHom r hr)
  have hdρ (v : Tangent G) : d (dθ v) = -(d v)ᵀ :=
    matrixLieDifferential_neg_transpose θ hs r hr hrθ v
  have hAsymm (v : Tangent ATorus) : (d (dj v))ᵀ = d (dj v) := by
    have h := hdρ (dj v)
    rw [hθdj, map_neg, neg_inj] at h
    exact h.symm
  have hmc {Y Z : Tangent G} (h : ⁅Y, Z⁆ = 0) : Commute (d Y) (d Z) := by
    have hh := congrArg d h
    rw [map_zero, d.map_lie, Ring.lie_def] at hh
    exact sub_eq_zero.mp hh
  have hpSymm : (d Xp)ᵀ = -d Xp := by
    have h := hdρ Xp
    rw [hXp] at h
    exact (neg_neg _).symm.trans (congrArg Neg.neg h.symm)
  have hmSymm : (d Xm)ᵀ = d Xm := by
    have h := hdρ Xm
    rw [hXm, map_neg, neg_inj] at h
    exact h.symm
  have hp := exp_line_mem_of_cartan_component P hP hT f S₀ r hr hr₀ j hj hj₀
    Xp Complex.I Complex.I_ne_zero
      ⟨hAsymm, fun v u ↦ hmc (hab v u), fun v ↦ hmc (hXpcomm v),
        isHermitian_I_smul_complex_of_transpose_eq_neg (d Xp) hpSymm⟩
  have hm := exp_line_mem_of_cartan_component P hP hT f S₀ r hr hr₀ j hj hj₀
    Xm 1 one_ne_zero
      ⟨hAsymm, fun v u ↦ hmc (hab v u), fun v ↦ hmc (hXmcomm v),
        by rw [one_smul]; exact isHermitian_complex_of_transpose_eq (d Xm) hmSymm⟩
  have hp' : Xp ∈ dj.toLinearMap.range := mem_range_torusDifferential_of_exp_line P hP.1 Xp hp
  have hm' : Xm ∈ dj.toLinearMap.range := mem_range_torusDifferential_of_exp_line P hP.1 Xm hm
  rw [← hsum]
  exact Submodule.add_mem _ hp' hm'

end OriginalGroup

end Langlands.RealCoveringGroups
