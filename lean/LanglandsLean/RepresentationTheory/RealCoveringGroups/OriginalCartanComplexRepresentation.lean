import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnitsAlgebraDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteRepresentationUnits
import LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The original faithful complex Cartan representation

The original real matrices are extended entrywise to the standard complex
Hermitian space. The original inverse-transpose identity gives adjoint
closure. Its actual differential and the original Cartan negation give
Hermitian symmetry on the entire original Lie centre.

The standard orthonormal basis identifies the original Hermitian vector
space with its finite coordinate functions only in the proof.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance faithfulCartanComplexRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The original faithful inverse-transpose realization gives an original
smooth faithful Hermitian representation, an injective actual differential,
adjoint stability and symmetric action of the full central Lie algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_faithful_cartan_complex_representation
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G] (n : ℕ) (θ : MulAut G)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ g, (R (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((R g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) [a.IsCartanSubalgebra]
    (hneg : ∀ X : a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) θ 1
      (X : GroupLieAlgebra 𝓘(ℝ, E) G) = -(X : GroupLieAlgebra 𝓘(ℝ, E) G)) :
    let W := EuclideanSpace ℂ (Fin n)
    let hW : Module.Finite ℂ W := inferInstance
    ∃ (ρ : Representation ℂ G W)
      (hρ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) hW ρ),
      Function.Injective ρ ∧
      Function.Injective (finiteRepresentationDifferential hW ρ hρ) ∧
      (∀ g : G, (ρ g).adjoint = ρ (θ g⁻¹)) ∧
      ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
        (finiteRepresentationDifferential hW ρ hρ Z).IsSymmetric := by
  let I := 𝓘(ℝ, E)
  let MR := Matrix (Fin n) (Fin n) ℝ
  let MC := Matrix (Fin n) (Fin n) ℂ
  let W := EuclideanSpace ℂ (Fin n)
  let F := Fin n → ℂ
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  let e : W ≃ₗ[ℂ] F := b.toBasis.equivFun
  let c : MR →ₐ[ℝ] MC := (Algebra.ofId ℝ ℂ).mapMatrix
  have hc : Function.Injective c := Matrix.map_injective Complex.ofReal_injective
  let u := Units.map c.toMonoidHom
  obtain ⟨hu, hdu⟩ := contMDiff_units_map_and_differential c
  let RC := u.comp R
  have hRC : ContMDiff I 𝓘(ℝ, MC) ∞ RC := hu.comp hR
  let C : MC ≃ₐ[ℂ] (F →L[ℂ] F) :=
    Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap F)
  let v := Units.map C.toMonoidHom
  obtain ⟨hv, hdv⟩ := contMDiff_units_map_and_differential (C.toAlgHom.restrictScalars ℝ)
  let RF := v.comp RC
  have hRF : ContMDiff I 𝓘(ℝ, F →L[ℂ] F) ∞ RF := hv.comp hRC
  let hW : Module.Finite ℂ W := inferInstance
  obtain ⟨ρ, hρ, hact, hdiff⟩ := exists_smoothFiniteRepresentation_of_units
    (I := I) hW e RF hRF
  let T : Module.End ℂ W ≃⋆ₐ[ℂ] MC := LinearMap.toMatrixOrthonormal b
  have hentry (f : Module.End ℂ W) (i j : Fin n) :
      T f i j = e (f (b j)) i := by
    change LinearMap.toMatrix b.toBasis b.toBasis f i j = _
    rw [LinearMap.toMatrix_apply]
    rfl
  have heb (j : Fin n) : e (b j) = Pi.single j 1 := by
    ext i
    change b.toBasis.equivFun (b.toBasis j) i = (Pi.single j (1 : ℂ) : F) i
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  let DR := (LieGroups.unitsLieAlgebraEquiv (A := MR)).toLieHom.comp
    (LieGroups.homLieHom R hR)
  let DC := (LieGroups.unitsLieAlgebraEquiv (A := MC)).toLieHom.comp
    (LieGroups.homLieHom RC hRC)
  have hDC (X : GroupLieAlgebra I G) : DC X = c (DR X) := by
    change LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, MC)) (u.comp R) X) = _
    rw [LieGroups.homLieDifferential_comp R u hR hu]
    exact hdu _
  have hDF (X : GroupLieAlgebra I G) :
      LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom RF hRF X) = C (DC X) := by
    change LieGroups.unitsLieAlgebraEquiv
      (LieGroups.homLieDifferential (I := I) (J := 𝓘(ℝ, F →L[ℂ] F)) (v.comp RC) X) = _
    rw [LieGroups.homLieDifferential_comp RC v hRC hv]
    exact hdv _
  have hpoint (g : G) (w : W) : e (ρ g w) = (RC g : MC) *ᵥ e w := by
    have h := hact g w
    change e (ρ g w) = C (RC g : MC) (e w) at h
    exact h
  have hT (g : G) : T (ρ g) = c (R g : MR) := by
    ext i j
    rw [hentry]
    have h := hpoint g (b j)
    rw [heb, Matrix.mulVec_single_one] at h
    have hi := congrFun h i
    change e (ρ g (b j)) i = c (R g : MR) i j at hi
    exact hi
  have hDT (X : GroupLieAlgebra I G) :
      T (finiteRepresentationDifferential hW ρ hρ X) = c (DR X) := by
    ext i j
    rw [hentry]
    have h := hdiff X (b j)
    change e (finiteRepresentationDifferential hW ρ hρ X (b j)) =
      LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom RF hRF X) (e (b j)) at h
    rw [hDF, hDC] at h
    change e (finiteRepresentationDifferential hW ρ hρ X (b j)) =
      c (DR X) *ᵥ e (b j) at h
    rw [heb, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have hρfaith : Function.Injective ρ := by
    intro g h hgh
    apply hRi
    apply Units.ext
    apply hc
    exact (hT g).symm.trans ((congrArg T hgh).trans (hT h))
  let : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRi]; infer_instance
  have hDR : Function.Injective DR := LieGroups.unitsLieAlgebraEquiv.injective.comp
    (injective_mfderiv_of_finite_ker (I := I) (J := 𝓘(ℝ, MR)) R hR)
  have hρdiff : Function.Injective (finiteRepresentationDifferential hW ρ hρ) := by
    intro X Y hXY
    apply hDR
    apply hc
    exact (hDT X).symm.trans ((congrArg T hXY).trans (hDT Y))
  have hρadj (g : G) : (ρ g).adjoint = ρ (θ g⁻¹) := by
    apply T.injective
    change T (star (ρ g)) = T (ρ (θ g⁻¹))
    calc
      T (star (ρ g)) = star (T (ρ g)) := map_star T _
      _ = star (c (R g : MR)) := congrArg star (hT g)
      _ = c (R (θ g⁻¹) : MR) := by
        have h := hRθ g⁻¹
        rw [map_inv R g, inv_inv] at h
        rw [h]
        ext i j
        change star (((R g : MR) j i : ℝ) : ℂ) = (((R g : MR) j i : ℝ) : ℂ)
        simp
      _ = T (ρ (θ g⁻¹)) := (hT _).symm
  refine ⟨ρ, hρ, hρfaith, hρdiff, hρadj, ?_⟩
  intro Z hZ
  have hZa : Z ∈ a := Langlands.RootData.center_le_of_isCartanSubalgebra a hZ
  have hZneg := hneg ⟨Z, hZa⟩
  have hs := matrixLieDifferential_neg_transpose θ hθ R hR hRθ Z
  change DR (mfderiv I I θ 1 Z) = -(DR Z)ᵀ at hs
  rw [hZneg, map_neg] at hs
  have hsym : (DR Z)ᵀ = DR Z := (neg_injective hs).symm
  apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
  change star (finiteRepresentationDifferential hW ρ hρ Z) =
    finiteRepresentationDifferential hW ρ hρ Z
  apply T.injective
  change T (star (finiteRepresentationDifferential hW ρ hρ Z)) =
    T (finiteRepresentationDifferential hW ρ hρ Z)
  calc
    T (star (finiteRepresentationDifferential hW ρ hρ Z)) =
        star (T (finiteRepresentationDifferential hW ρ hρ Z)) := map_star T _
    _ = star (c (DR Z)) := congrArg star (hDT Z)
    _ = c (DR Z) := by
      ext i j
      have hij := congrArg (fun A : MR ↦ A i j) hsym
      change star ((DR Z j i : ℝ) : ℂ) = ((DR Z i j : ℝ) : ℂ)
      simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) hij
    _ = T (finiteRepresentationDifferential hW ρ hρ Z) := (hDT Z).symm

end Langlands.RealCoveringGroups
