import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.BorelMatrixOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.BorelAlgebraicOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanComplexification
import TauCeti.Geometry.Lie.AutomaticSmoothness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity

/-!
# Exponentials for the compact comparison of Borels

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra
open Langlands.AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "Mat" n:arg => Matrix (Fin n) (Fin n) ℝ
local notation "CMat" n:arg => Matrix (Fin n) (Fin n) ℂ

variable (G : Scheme) [G.Over S] [IsAlgebraicGroup G S] [IsAffine G] [Smooth (G ↘ S)]

local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "Tangent" => GroupLieAlgebra IG (points ℝ G ℝ)

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
private local instance : TopologicalSpace (points ℝ G ℝ) := realPointsTopology G
private local instance : T2Space (points ℝ G ℝ) := realPoints_t2Space G
private local instance : ChartedSpace (Fin (realPointsDimension G) → ℝ) (points ℝ G ℝ) :=
  realPointsChartedSpace G
private local instance : LieGroup IG ∞ (points ℝ G ℝ) := realPoints_lieGroup G
private local instance (n : ℕ) : CompleteSpace (Mat n) := FiniteDimensional.complete ℝ _
private local instance (n : ℕ) : ChartedSpace (Mat n) (Matrix.GeneralLinearGroup (Fin n) ℝ) :=
  Units.instChartedSpace
private local instance : FiniteDimensional ℝ Tangent :=
  inferInstanceAs (FiniteDimensional ℝ (Fin (realPointsDimension G) → ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the original real matrix representation. -/
def realPointMatrixDifferential {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (hf : ContMDiff IG 𝓘(ℝ, Mat n) ∞ (generalLinearRealPointHom G n f)) :
    Tangent →ₗ⁅ℝ⁆ Mat n :=
  (LieGroups.unitsLieAlgebraEquiv (A := Mat n)).toLieHom.comp
    (LieGroups.homLieHom (generalLinearRealPointHom G n f) hf)

set_option backward.isDefEq.respectTransparency false in
/-- The real matrix representation intertwines the two exponential maps
through its differential. -/
theorem realPointMatrixDifferential_exp {n : ℕ}
    (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (hf : ContMDiff IG 𝓘(ℝ, Mat n) ∞ (generalLinearRealPointHom G n f)) (x : Tangent) :
    (generalLinearRealPointHom G n f (lieGroupExp (I := IG) x) : Mat n) =
      NormedSpace.exp (realPointMatrixDifferential G f hf x) := by
  rw [lieGroupExp_naturality (generalLinearRealPointHom G n f) hf, units_val_lieGroupExp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The invariant Gram identity differentiates to the Cartan identity. -/
theorem realPointMatrixDifferential_gram
    (ϑ : Grp.mk (G.asOver S) ⟶ Grp.mk (G.asOver S))
    (θ : MulAut (points ℝ G ℝ)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hs : ContMDiff IG IG ∞ θ)
    (τ : Tangent ≃ₗ⁅ℝ⁆ Tangent)
    (hτd : ∀ x, τ x = mfderiv IG IG θ (1 : points ℝ G ℝ) x)
    {n : ℕ} (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (P : Mat n)
    (hform : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (p : points ℝ G B),
      (generalLinearPointHom G n B f (p ≫ ϑ.hom.hom) : Matrix (Fin n) (Fin n) B)ᵀ *
        (algebraMap ℝ B).mapMatrix P * (generalLinearPointHom G n B f p : Matrix (Fin n) (Fin n) B) =
        (algebraMap ℝ B).mapMatrix P)
    (hr : ContMDiff IG 𝓘(ℝ, Mat n) ∞ (generalLinearRealPointHom G n f))
    (x : Tangent) :
    (realPointMatrixDifferential G f hr (τ x))ᵀ * P + P * realPointMatrixDifferential G f hr x = 0 := by
  let M := Mat n
  let r := generalLinearRealPointHom G n f
  let D := realPointMatrixDifferential G f hr
  change (D (τ x))ᵀ * P + P * D x = 0
  have hline (x : Tangent) (t : ℝ) : (r (lieGroupExp (I := IG) (t • x)) : M) =
      NormedSpace.exp (t • D x) := by
    rw [realPointMatrixDifferential_exp G f hr, map_smul]
  have hθline (x : Tangent) (t : ℝ) :
      θ (lieGroupExp (I := IG) (t • x)) = lieGroupExp (I := IG) (t • τ x) := by
    change θ.toMonoidHom (lieGroupExp (I := IG) (t • x)) = _
    rw [lieGroupExp_naturality θ.toMonoidHom hs]
    change lieGroupExp (I := IG) (mfderiv IG IG θ (1 : points ℝ G ℝ) (t • x)) = _
    rw [← hτd, map_smul]
  let T : M →L[ℝ] M := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hT : T 1 = 1 := Matrix.transpose_one
  apply linear_gram_identity_of_exponential T hT P (D x) (D (τ x))
  intro t
  let p := lieGroupExp (I := IG) (t • x)
  have h := hform ℝ p
  change (r (p ≫ ϑ.hom.hom) : M)ᵀ * ((algebraMap ℝ ℝ).mapMatrix P) * (r p : M) =
    (algebraMap ℝ ℝ).mapMatrix P at h
  rw [show (algebraMap ℝ ℝ).mapMatrix P = P from Matrix.ext fun _ _ ↦ rfl,
    ← hθ, show θ p = lieGroupExp (I := IG) (t • τ x) from hθline x t,
    hline, show (r p : M) = NormedSpace.exp (t • D x) from hline x t] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The compact conjugacy can be realized in the prescribed faithful
representation with its invariant positive Gram matrix. -/
theorem exists_original_compactPoint_borelLie_inclusion_of_gram
    [GeometricallyConnected (G ↘ S)]
    (ϑ : Grp.mk (G.asOver S) ⟶ Grp.mk (G.asOver S)) (hϑ : ϑ ≫ ϑ = 𝟙 _)
    (θ : MulAut (points ℝ G ℝ)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hs : ContMDiff IG IG ∞ θ)
    (hc : @IsCompact (points ℝ G ℂ) (complexPointsTopology G)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z})
    (τ : Tangent ≃ₗ⁅ℝ⁆ Tangent) (hτ : Function.Involutive τ)
    (hτd : ∀ x, τ x = mfderiv IG IG θ (1 : points ℝ G ℝ) x)
    {n : ℕ} (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left]
    (P : Mat n) (hP : IsUnit P)
    (hform : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (p : points ℝ G B),
      (generalLinearPointHom G n B f (p ≫ ϑ.hom.hom) : Matrix (Fin n) (Fin n) B)ᵀ *
        (algebraMap ℝ B).mapMatrix P * (generalLinearPointHom G n B f p : Matrix (Fin n) (Fin n) B) =
        (algebraMap ℝ B).mapMatrix P)
    (hr : ContMDiff IG 𝓘(ℝ, Mat n) ∞ (generalLinearRealPointHom G n f))
    (b b₀ : LieSubalgebra ℝ Tangent) [IsSolvable b]
    (hspan : b₀.toSubmodule ⊔ b₀.toSubmodule.map τ.toLinearMap = ⊤)
    (hn : (complexifiedLieSubalgebra b₀).normalizer = complexifiedLieSubalgebra b₀) :
    ∃ (z : points ℝ G ℂ) (e : (ℂ ⊗[ℝ] Tangent) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent)),
      z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z ∧
      (complexifiedLieSubalgebra b).map e.toLieHom ≤ complexifiedLieSubalgebra b₀ ∧
      ∀ X, complexifiedLieMatrix (realPointMatrixDifferential G f hr) (e X) =
        (generalLinearPointHom G n ℂ f z⁻¹ : CMat n) *
          complexifiedLieMatrix (realPointMatrixDifferential G f hr) X *
          (generalLinearPointHom G n ℂ f z : CMat n) := by
  let M := Mat n
  let A := CMat n
  let r := generalLinearRealPointHom G n f
  let R := generalLinearPointHom G n ℂ f
  let D := realPointMatrixDifferential G f hr
  let E := complexifiedLieMatrix D
  let : Finite r.ker := by
    rw [r.ker_eq_bot_iff.mpr (injective_generalLinearRealPointHom G n f)]
    infer_instance
  have hD : Function.Injective D :=
    (LieGroups.unitsLieAlgebraEquiv (A := M)).injective.comp (injective_mfderiv_of_finite_ker r hr)
  let θc : points ℝ G ℂ →* points ℝ G ℂ :=
    ((yonedaGrp.map ϑ).app (op (specOver ℝ ℂ))).hom
  let σc : points ℝ G ℂ →* points ℝ G ℂ :=
    { toFun := points.map ℝ G Complex.conjAe.toAlgHom
      map_one' := MonObj.comp_one _
      map_mul' := points.map_is_group_hom ℝ G Complex.conjAe.toAlgHom }
  let U := (θc.eqLocus σc).map R
  let : TopologicalSpace (points ℝ G ℂ) := complexPointsTopology G
  have hU : IsCompact (U : Set Aˣ) := hc.image (continuous_generalLinearComplexPointHom G n f)
  have hline (x : Tangent) (t : ℝ) : (r (lieGroupExp (I := IG) (t • x)) : M) =
      NormedSpace.exp (t • D x) := by
    rw [realPointMatrixDifferential_exp G f hr, map_smul]
  have hgram := realPointMatrixDifferential_gram G ϑ θ hθ hs τ hτd f P hform hr
  have hexp (x y : Tangent) (hx : τ x = x) (hy : τ y = -y) (t : ℝ) :
      ∃ u ∈ U, (↑u : A) = NormedSpace.exp (t • E ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y)) := by
    have hX := hgram x
    have hY := hgram y
    rw [hx] at hX
    rw [hy, map_neg, Matrix.transpose_neg, neg_mul] at hY
    obtain ⟨z, hz, hzexp⟩ := exists_compactRealForm_matrixExponential G n f ϑ P hP
      (hform ℂ) (D x) (D y) hX hY
      (fun s ↦ ⟨_, hline x s⟩) (fun s ↦ ⟨_, hline y s⟩) t
    refine ⟨R z, ⟨z, hz, rfl⟩, ?_⟩
    simpa only [E, map_add, complexifiedLieMatrix_tmul, one_smul] using hzexp
  have hstable (u : Aˣ) (hu : u ∈ U) (X : A) (hX : X ∈ E.range) :
      (↑u⁻¹ : A) * X * ↑u ∈ E.range := by
    obtain ⟨z, _, rfl⟩ := hu
    obtain ⟨X, rfl⟩ := hX
    let J := conjugateMatrixLieHom (R z)
    change J (E X) ∈ E.range
    have hs₁ (x : Tangent) : J (E ((1 : ℂ) ⊗ₜ[ℝ] x)) ∈ E.range := by
      obtain ⟨y, w, h⟩ := conjugate_realDifferential_eq_complexified G f hr z⁻¹ x
      change (R z⁻¹ : A) * (algebraMap ℝ ℂ).mapMatrix (D x) * (R (z⁻¹)⁻¹ : A) = _ at h
      rw [inv_inv, map_inv R] at h
      refine ⟨(1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] w, ?_⟩
      change complexifiedLieMatrix D ((1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] w) =
        J (complexifiedLieMatrix D ((1 : ℂ) ⊗ₜ[ℝ] x))
      rw [map_add, complexifiedLieMatrix_tmul, complexifiedLieMatrix_tmul,
        complexifiedLieMatrix_tmul, one_smul, one_smul]
      exact h.symm
    have hX := complexification_eq_parts X
    rw [hX, map_add, map_add]
    apply E.range.add_mem (hs₁ _)
    rw [show (Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm X) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.imLm X) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul]
    exact E.range.smul_mem Complex.I (hs₁ _)
  obtain ⟨u, ⟨z, hz, rfl⟩, e, he, hmat⟩ :=
    exists_compact_conjugate_complexifiedBorel_le_of_sup_map_eq_top
      D hD τ hτ b b₀ hspan hn U hU hstable hexp
  refine ⟨z, e, hz, he, ?_⟩
  intro X
  rw [map_inv R]
  exact hmat X

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- A compact point conjugates the prescribed solvable subalgebra into the
complexification of the self-normalizing standard Borel when that Borel and
its transform under the involution span the real Lie algebra. -/
theorem exists_original_compactPoint_borelLie_inclusion_of_sup_map_eq_top
    [GeometricallyConnected (G ↘ S)]
    (ϑ : Grp.mk (G.asOver S) ⟶ Grp.mk (G.asOver S)) (hϑ : ϑ ≫ ϑ = 𝟙 _)
    (θ : MulAut (points ℝ G ℝ)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hs : ContMDiff IG IG ∞ θ)
    (hc : @IsCompact (points ℝ G ℂ) (complexPointsTopology G)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z})
    (τ : Tangent ≃ₗ⁅ℝ⁆ Tangent) (hτ : Function.Involutive τ)
    (hτd : ∀ x, τ x = mfderiv IG IG θ (1 : points ℝ G ℝ) x)
    (b b₀ : LieSubalgebra ℝ Tangent) [IsSolvable b]
    (hspan : b₀.toSubmodule ⊔ b₀.toSubmodule.map τ.toLinearMap = ⊤)
    (hn : (complexifiedLieSubalgebra b₀).normalizer = complexifiedLieSubalgebra b₀) :
    ∃ (n : ℕ) (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
      (hf : IsClosedImmersion f.hom.hom.left)
      (hr : ContMDiff IG 𝓘(ℝ, Mat n) ∞ (generalLinearRealPointHom G n f))
      (z : points ℝ G ℂ) (e : (ℂ ⊗[ℝ] Tangent) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent)),
      z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z ∧
      (complexifiedLieSubalgebra b).map e.toLieHom ≤ complexifiedLieSubalgebra b₀ ∧
      ∀ X, complexifiedLieMatrix (realPointMatrixDifferential G f hr) (e X) =
        (generalLinearPointHom G n ℂ f z⁻¹ : CMat n) *
          complexifiedLieMatrix (realPointMatrixDifferential G f hr) X *
          (generalLinearPointHom G n ℂ f z : CMat n) := by
  obtain ⟨n, f, hf, P, hP, hform⟩ := exists_faithful_cartanGram_of_compact_realForm_of_separates
    G ϑ hc (compactRealForm_separates_of_complexification_isDomain G ϑ hϑ
      (isDomain_complexification_of_geometricallyConnected G))
  let : IsClosedImmersion f.hom.hom.left := hf
  have hr : ContMDiff IG 𝓘(ℝ, Mat n) ∞ (generalLinearRealPointHom G n f) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      (continuous_generalLinearRealPointHom G n f)
  obtain ⟨z, e, hz, he, hmat⟩ :=
    exists_original_compactPoint_borelLie_inclusion_of_gram G ϑ hϑ θ hθ hs hc τ hτ hτd f P hP.isUnit hform hr b b₀ hspan hn
  exact ⟨n, f, hf, hr, z, e, hz, he, hmat⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The prescribed solvable real Lie subalgebra is carried into the
complexified standard Borel by the adjoint action of a point in the
actual compact real form. The adjoint action is expressed in a faithful
matrix realization of the original algebraic group. -/
theorem exists_original_compactPoint_borelLie_inclusion
    [GeometricallyConnected (G ↘ S)] [IsSemisimple ℝ Tangent] [IsKilling ℝ Tangent]
    (ϑ : Grp.mk (G.asOver S) ⟶ Grp.mk (G.asOver S)) (hϑ : ϑ ≫ ϑ = 𝟙 _)
    (θ : MulAut (points ℝ G ℝ)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hs : ContMDiff IG IG ∞ θ)
    (hc : @IsCompact (points ℝ G ℂ) (complexPointsTopology G)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z})
    (τ : Tangent ≃ₗ⁅ℝ⁆ Tangent) (hτ : IsCartanInvolution τ)
    (hτd : ∀ x, τ x = mfderiv IG IG θ (1 : points ℝ G ℝ) x)
    (b b₀ : LieSubalgebra ℝ Tangent) [IsSolvable b]
    (hb₀ : (killingForm ℂ (ℂ ⊗[ℝ] Tangent)).orthogonal
        (complexifiedLieSubalgebra b₀).toSubmodule ≤
      (complexifiedLieSubalgebra b₀).toSubmodule)
    (hn : (complexifiedLieSubalgebra b₀).normalizer = complexifiedLieSubalgebra b₀) :
    ∃ (n : ℕ) (f : Grp.mk (G.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
      (hf : IsClosedImmersion f.hom.hom.left)
      (hr : ContMDiff IG 𝓘(ℝ, Mat n) ∞ (generalLinearRealPointHom G n f))
      (z : points ℝ G ℂ) (e : (ℂ ⊗[ℝ] Tangent) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent)),
      z ≫ ϑ.hom.hom = points.map ℝ G Complex.conjAe.toAlgHom z ∧
      (complexifiedLieSubalgebra b).map e.toLieHom ≤ complexifiedLieSubalgebra b₀ ∧
      ∀ X, complexifiedLieMatrix (realPointMatrixDifferential G f hr) (e X) =
        (generalLinearPointHom G n ℂ f z⁻¹ : CMat n) *
          complexifiedLieMatrix (realPointMatrixDifferential G f hr) X *
          (generalLinearPointHom G n ℂ f z : CMat n) := by
  obtain ⟨hspan, _, _⟩ := complexified_borel_sup_and_inf_sup_orthogonal τ hτ b₀ hb₀
  exact exists_original_compactPoint_borelLie_inclusion_of_sup_map_eq_top G ϑ hϑ θ hθ hs hc τ hτ.1 hτd b b₀
    (sup_map_eq_top_of_complexified_sup_map_eq_top b₀ τ hspan) hn


end Langlands.RealCoveringGroups

end
end


section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite LieAlgebra
open Langlands.AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local notation "S" => Spec (CommRingCat.of ℝ)
local notation "pt" => specOver ℝ ℝ
local notation "ct" => specOver ℝ ℂ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)
local notation "Mat" n:arg => Matrix (Fin n) (Fin n) ℝ
local notation "CMat" n:arg => Matrix (Fin n) (Fin n) ℂ

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicitySmooth originalRealLieSimplicityTopology originalRealLieSimplicityCharts
  originalRealLieSimplicityLieGroup originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityFinite

private local instance (n : ℕ) : CompleteSpace (Mat n) := FiniteDimensional.complete ℝ _

private abbrev realHom {G H : Grp (Over S)} (f : H ⟶ G) :
    (pt ⟶ H.X) →* (pt ⟶ G.X) := ((yonedaGrp.map f).app (op pt)).hom

/-- The matrix realization of real points of the bundled group. -/
abbrev subgroupRealMatrixHom {G : Grp (Over S)} {n : ℕ}
    (f : G ⟶ GeneralLinear.groupScheme ℝ n) : (pt ⟶ G.X) →* (Mat n)ˣ :=
  generalLinearRealPointHom G.X.left n f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Complex Lie inclusion under conjugation gives point inclusion for
the exponential of every original real tangent vector. -/
theorem complex_point_conjugate_exponential_mem_of_borelLie_le
    {G H P : Grp (Over S)} [IsAffine G.X.left] [Smooth G.X.hom]
    [IsAffine H.X.left] [Smooth H.X.hom] [IsAffine P.X.left] [Smooth P.X.hom]
    (i : H ⟶ G) (j : P ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (hi : ContMDiff (Chart H) (Chart G) ∞ (realHom i))
    (hj : ContMDiff (Chart P) (Chart G) ∞ (realHom j))
    {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
    [IsClosedImmersion f.hom.hom.left]
    (hf : ContMDiff (Chart G) 𝓘(ℝ, Mat n) ∞ (subgroupRealMatrixHom f))
    (z : ct ⟶ G.X) (e : (ℂ ⊗[ℝ] Tangent G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] Tangent G)) :
    let d := (LieGroups.unitsLieAlgebraEquiv (A := Mat n)).toLieHom.comp
      (LieGroups.homLieHom (subgroupRealMatrixHom f) hf)
    let E := complexifiedLieMatrix d
    let R := generalLinearPointHom G.X.left n ℂ f
    (∀ X, E (e X) = (R z⁻¹ : CMat n) * E X * (R z : CMat n)) →
    (complexifiedLieSubalgebra (LieGroups.homLieHom (realHom i) hi).range).map e.toLieHom ≤
      complexifiedLieSubalgebra (LieGroups.homLieHom (realHom j) hj).range →
    ∀ X : Tangent H, ∃ p : ct ⟶ P.X,
      p ≫ j.hom.hom =
        z⁻¹ * (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫
          realHom i (lieGroupExp (I := Chart H) X)) * z := by
  intro d E R hmat hinc X
  let di := LieGroups.homLieHom (realHom i) hi
  let dj := LieGroups.homLieHom (realHom j) hj
  let r := subgroupRealMatrixHom f
  let Z := e ((1 : ℂ) ⊗ₜ[ℝ] di X)
  have hZ : Z ∈ complexifiedLieSubalgebra dj.range :=
    hinc ⟨_, ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨di X, di.mem_range_self X⟩ : di.range), rfl⟩, rfl⟩
  obtain ⟨hr, hs⟩ := (mem_complexifiedLieSubalgebra_iff dj.range Z).mp hZ
  obtain ⟨Y, hY⟩ := hr
  obtain ⟨W, hW⟩ := hs
  have hZparts : Z = (1 : ℂ) ⊗ₜ[ℝ] dj Y + Complex.I ⊗ₜ[ℝ] dj W := by
    have h := complexification_eq_parts Z
    rwa [← hY, ← hW] at h
  let g := j ≫ f
  let : IsClosedImmersion g.hom.hom.left := by
    change IsClosedImmersion (j.hom.hom.left ≫ f.hom.hom.left)
    infer_instance
  have hGline (V : Tangent G) :
      (r (lieGroupExp (I := Chart G) (G := pt ⟶ G.X) V) : Mat n) = NormedSpace.exp (d V) := by
    rw [lieGroupExp_naturality r hf, units_val_lieGroupExp]
    rfl
  have hPline (V : Tangent P) (t : ℝ) :
      (GeneralLinear.schemePointsMulEquiv n ℝ
        (lieGroupExp (I := Chart P) (G := pt ⟶ P.X) (t • V) ≫ g.hom.hom) : Mat n) =
      NormedSpace.exp (t • d (dj V)) := by
    change (r (realHom j (lieGroupExp (I := Chart P) (t • V))) : Mat n) = _
    rw [lieGroupExp_naturality (realHom j) hj, hGline]
    change NormedSpace.exp (d (dj (t • V))) = _
    rw [map_smul, map_smul]
  obtain ⟨p, hp⟩ := exists_complexPoint_of_matrixExponential_linearCombination P g
    (d (dj Y)) (d (dj W)) (fun t ↦ ⟨_, hPline Y t⟩) (fun t ↦ ⟨_, hPline W t⟩) 1 Complex.I
  refine ⟨p, ?_⟩
  apply (injective_generalLinearPointHom G.X.left n ℂ f)
  apply Units.ext
  change (R (p ≫ j.hom.hom) : CMat n) =
    (R (z⁻¹ * (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫
      realHom i (lieGroupExp (I := Chart H) X)) * z) : CMat n)
  have hp' : (R (p ≫ j.hom.hom) : CMat n) = NormedSpace.exp (E Z) := by
    change (GeneralLinear.schemePointsMulEquiv n ℂ (p ≫ g.hom.hom) : CMat n) = _
    rw [hp, hZparts]
    simp only [E, map_add, complexifiedLieMatrix_tmul, one_smul]
  rw [hp', hmat, map_mul, map_mul, Units.val_mul, Units.val_mul]
  have hRexp : (R (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫
      realHom i (lieGroupExp (I := Chart H) X)) : CMat n) =
      NormedSpace.exp ((algebraMap ℝ ℂ).mapMatrix (d (di X))) := by
    let φ := (Algebra.ofId ℝ ℂ).mapMatrix (m := Fin n)
    let : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℝ _
    let : NormedAlgebra ℚ (CMat n) := NormedAlgebra.restrictScalars ℚ ℝ _
    let p₀ := realHom i (lieGroupExp (I := Chart H) X)
    have he := congrArg Units.val
      (GeneralLinear.schemePointsMulEquiv_mapValue n ℝ (Algebra.ofId ℝ ℂ) (p₀ ≫ f.hom.hom))
    change (R (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p₀) : CMat n) = φ (r p₀) at he
    change (R (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ p₀) : CMat n) = _
    rw [he, show (r p₀ : Mat n) = NormedSpace.exp (d (di X)) by
      unfold p₀
      rw [lieGroupExp_naturality (realHom i) hi, hGline]
      rfl, NormedSpace.map_exp φ (φ.toLinearMap.toContinuousLinearMap.continuous)]
    rfl
  rw [hRexp, map_inv R]
  simp only [E, complexifiedLieMatrix_tmul, one_smul]
  let : NormedAlgebra ℚ (CMat n) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact NormedSpace.exp_units_conj' (R z) _


end Langlands.RealCoveringGroups

end
end

