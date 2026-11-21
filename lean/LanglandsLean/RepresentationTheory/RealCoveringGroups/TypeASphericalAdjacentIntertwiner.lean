import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootIntegralIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalLevelTwoIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAUpperTriangularRootDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalTangent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGeneralLinearRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCentralRadical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACartanInducingCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalParameterReflection

/-! # Adjacent simple-root intertwining for the real general linear group -/

noncomputable section

open Matrix LieAlgebra LieModule Representation
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] normalizedInducingRepresentation smoothFiniteCoinducedSubrepresentation
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "Mat" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "M" => ((B) ⊓ (K) : Subgroup G)
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "Tᵦ" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (id : J → J))
local notation "Tₖ" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))
local notation "Iₖ" => 𝓘(ℝ, Tₖ)
local notation "𝔤" => GroupLieAlgebra Iₘ G
local notation "D" => (LieGroups.unitsLieAlgebraEquiv (A := Mat))
local notation "a" => ((typeAMatrixDiagonalCartan J).comap (D).toLieHom)
local notation "C" => Fin (Fintype.card J - 2)
local notation "κ" =>
  ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
    (typeASpecialOrthogonalToDeterminantKernel (J := J)))
local notation "rot[" e "]" => (fun t ↦ κ (typeACompactPlaneRotation (e) t))
local notation "P[" ν "]" =>
  normalizedPrincipalSeries Iₘ B K (1 : B →* ↥M) typeAUpperTriangularLog
    (Representation.trivial ℂ ↥M ℂ) (typeAMatrixPositiveRoots J) (ν)
local notation "d[" ν "]" =>
  normalizedPrincipalSeriesLieAction Iₘ B K (1 : B →* ↥M) typeAUpperTriangularLog
    (Representation.trivial ℂ ↥M ℂ) (typeAMatrixPositiveRoots J) (ν)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The positive real simple-root integral acts on the original scalar
principal series and is bijective on level-two multiplicities away from one.

Blueprint: unitary_shimura.type_a_spherical_adjacent_intertwiner
-/
theorem exists_typeASphericalAdjacentIntertwiner (o : J) {n : ℕ} (order : J ≃o Fin n)
    (i j : J) (hstep : (order j).val = (order i).val + 1)
    (lam : J → ℝ) (hs : 0 < lam i - lam j) :
    let := typeAOrthogonalChartedSpace o
    let ν := typeAMatrixParameter lam
    let η := typeAMatrixParameter (lam ∘ Equiv.swap i j)
    let s := lam i - lam j
    let mass := ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ)
    let P := P[ν]
    let Q := P[η]
    let dP := d[ν]
    let dQ := d[η]
    ∃ (e : Fin 2 ⊕ C ≃ J) (_ : e (.inl 0) = i) (_ : e (.inl 1) = j)
      (hzero : rot[e] 0 = 1)
      (T : P.toRepresentation.IntertwiningMap Q.toRepresentation),
      (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
          f.val.val ((rot[e] t * u : K) : G)) ∧
      (∀ (X : ℂ ⊗[ℝ] 𝔤) (f : P.toSubmodule), T (dP X f) = dQ X (T f)) ∧
      (∀ (v : Representation.invariants (V := P.toSubmodule) P.toRepresentation)
        (w : Representation.invariants (V := Q.toSubmodule) Q.toRepresentation),
        v.val.val.val (1 : G) = 1 → w.val.val.val (1 : G) = 1 →
        T (v : P.toSubmodule) = mass • (w : Q.toSubmodule)) ∧
      mass ≠ 0 ∧
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
        (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
        (hμ : IsSmoothFiniteRepresentation (I := Iₖ) hV μ),
        (∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
          (rootCompactGenerator rot[e] hzero)).HasEigenvalue z → ‖z‖ ≤ 2) →
        s ≠ 1 → Function.Bijective (fun f : μ.IntertwiningMap P.toRepresentation ↦
          T.comp f) := by
  intro atlas ν η s mass P Q dP dQ
  let := atlas
  let := typeAUpperTriangularChartedSpace (J := J)
  let := lieGroup_typeAUpperTriangular (J := J)
  let := lieGroup_typeAOrthogonal o
  let := compactSpace_typeAGeneralLinearOrthogonalSubgroup o
  let := finite_typeATriangularOrthogonalInf (J := J)
  let _ : FiniteDimensional ℝ 𝔤 := FiniteDimensional.of_injective (D).toLinearMap (D).injective
  let := typeAMatrix_hasCentralRadical_of_lieEquiv (D)
  let := typeAMatrixDiagonalCartan_comap_isCartan (D)
  let := isTriangularizable_typeAMatrixDiagonalCartan_comap (D)
  let m : B →* ↥M := 1
  have hm : Continuous m := continuous_const
  let R : G →* Matˣ := MonoidHom.id _
  have hR : ContMDiff Iₘ Iₘ ∞ R := contMDiff_id
  obtain ⟨b, k, hb, hk, hfac⟩ := exists_typeASmoothTriangularOrthogonalFactors o
  obtain ⟨H, hHstrict⟩ := exists_typeAMatrixDiagonal_strictAnti (D)
  have hregular := typeAMatrixDiagonal_root_ne_zero_of_strictAnti (D) H hHstrict
  have hij : i < j := order.lt_iff_lt.mp (show (order i).val < (order j).val by omega)
  obtain ⟨α, hα⟩ := exists_typeAMatrixDiagonal_root_of_pair (D) i j hij.ne
  have hsimple := isAddIndecomposable_typeAMatrixDiagonal_of_consecutive
    (D) order H hHstrict i j hstep α hα
  choose p q e φ hpq he₀ he₁ hcoord _ hmatrixH hφ hcartan hweight hτ hΦ hdΦ hrot
    using exists_typeAGeneralLinearRootData o
  obtain ⟨hp, hq⟩ := typeAMatrixDiagonal_difference_pair_eq (D) hij.ne
    (fun X ↦ (hα X).symm.trans (hcoord α X))
  have he₀' : e α (.inl 0) = i := (he₀ α).trans hp.symm
  have he₁' : e α (.inl 1) = j := (he₁ α).trans hq.symm
  have hpi : rot[e α] Real.pi ∈ (B).comap (K).subtype :=
    typeAPlaneRotation_pi_mem_upperTriangular (e α)
  have hconj (x : (B).comap (K).subtype) :
      (∀ t : ℝ, rot[e α] t * (x : K) = (x : K) * rot[e α] t) ∨
      (∀ t : ℝ, rot[e α] t * (x : K) = (x : K) * rot[e α] (-t)) := by
    by_cases hx : (x.val.val.val : Mat) (e α (.inl 0)) (e α (.inl 0)) =
        (x.val.val.val : Mat) (e α (.inl 1)) (e α (.inl 1))
    · exact Or.inl fun t ↦ by
        simpa only [if_pos hx] using typeAPlaneRotation_mul_diagonalSign (e α) x t
    · exact Or.inr fun t ↦ by
        simpa only [if_neg hx] using typeAPlaneRotation_mul_diagonalSign (e α) x t
  let c := typeAMatrixDiagonalCoordinates_comap (D)
  have hcoroot : c ⟨φ α sl2H, hcartan α⟩ = Pi.single i 1 - Pi.single j 1 := by
    apply typeAMatrixCoordinates_coroot (D)
    simpa only [← hp, ← hq] using hmatrixH α
  have hroot : (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap =
      LinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) i -
        LinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) j :=
    typeAMatrixRoot_comp_coordinates (D) i j (α.1 : a →ₗ[ℝ] ℝ) hα
  have hroots := typeAMatrixPositiveRoots_eq_image (D) H hHstrict
  have hν : ν (c ⟨φ α sl2H, hcartan α⟩) = (s : ℂ) := by
    rw [hcoroot]
    exact typeAMatrixParameter_coroot lam i j
  have hη : ν - ν (c ⟨φ α sl2H, hcartan α⟩) •
      (Algebra.linearMap ℝ ℂ).comp ((α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap) = η := by
    rw [hcoroot, hroot]
    exact typeAMatrixParameter_coordinateReflection lam i j hij.ne
  have hlog := contMDiff_typeAUpperTriangularLog (J := J)
  have hsq := sq_typeATriangularOrthogonalInf (J := J)
  have hT := exists_original_simple_root_real_integral_lie_intertwiner
    (EG := Mat) (EB := Tᵦ) (EK := Tₖ) («G» := G) (A := J → ℝ) («D» := Mat)
    B K M rfl hsq
    (contMDiff_typeAUpperTriangular_subtype (J := J)) (contMDiff_typeAOrthogonal_subtype o)
    R hR (fun _ _ h ↦ h) a (typeAMatrixCartanInvolution (D))
    (typeAMatrixCartanInvolution_diagonal (D)) φ hφ hcartan hweight hτ H hregular
    (typeAUpperTriangular_differential_eq_cartan_sup_positiveRoots H hHstrict)
    (surjective_typeATriangularOrthogonal_tangentSum o)
    m typeAUpperTriangularLog hm hlog c (mfderiv_typeAUpperTriangularLog_cartan (J := J))
    b k hfac hb hk α hsimple rot[e α] (hrot α) hpi hconj
    (typeAGeneralLinearPlaneInclusion (e α)) (hΦ α) (hdΦ α) ν (s := s) hs hν
  let integralStatement (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (ξ : (J → ℝ) →ₗ[ℝ] ℂ) : Prop :=
    let P₀ := normalizedPrincipalSeries Iₘ B K m typeAUpperTriangularLog
      (Representation.trivial ℂ ↥M ℂ) roots ν
    let Q₀ := normalizedPrincipalSeries Iₘ B K m typeAUpperTriangularLog
      (Representation.trivial ℂ ↥M ℂ) roots ξ
    let d₀ := normalizedPrincipalSeriesLieAction Iₘ B K m typeAUpperTriangularLog
      (Representation.trivial ℂ ↥M ℂ) roots ν
    let d₁ := normalizedPrincipalSeriesLieAction Iₘ B K m typeAUpperTriangularLog
      (Representation.trivial ℂ ↥M ℂ) roots ξ
    ∃ T : P₀.toRepresentation.IntertwiningMap Q₀.toRepresentation,
      (∀ (f : P₀.toSubmodule) (u : K), (T f).val.val (u : G) =
        ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
          f.val.val ((rot[e α] t * u : K) : G)) ∧
      (∀ (X : ℂ ⊗[ℝ] 𝔤) (f : P₀.toSubmodule), T (d₀ X f) = d₁ X (T f)) ∧
      (∀ (v : Representation.invariants (V := P₀.toSubmodule) P₀.toRepresentation)
        (w : Representation.invariants (V := Q₀.toSubmodule) Q₀.toRepresentation),
        v.val.val.val (1 : G) = 1 → w.val.val.val (1 : G) = 1 →
        T (v : P₀.toSubmodule) = mass • (w : Q₀.toSubmodule)) ∧ mass ≠ 0
  let roots₀ : Finset ((J → ℝ) →ₗ[ℝ] ℝ) := by
    classical
    exact (Finset.univ.filter (fun β : (a).root ↦ 0 < β.1 H)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
  let η₀ := ν - ν (c ⟨φ α sl2H, hcartan α⟩) •
    (Algebra.linearMap ℝ ℂ).comp ((α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
  have hT₀ : integralStatement roots₀ η₀ := by
    obtain ⟨T, hval, hlie, hspherical, hmass, _⟩ := hT
    exact ⟨T, hval, hlie, hspherical, hmass⟩
  have hΔ : roots₀ = typeAMatrixPositiveRoots J := hroots
  have hξ : η₀ = η := hη
  have hT₁ : integralStatement (typeAMatrixPositiveRoots J) η :=
    (congrArg₂ integralStatement hΔ hξ).mp hT₀
  obtain ⟨T, hval, hlie, hspherical, hmass⟩ := hT₁
  have hperiod : rot[e α] (2 * Real.pi) = 1 := by
    change κ (typeACompactPlaneRotation (e α) (2 * Real.pi)) = 1
    rw [typeACompactPlaneRotation_two_pi, map_one]
  refine ⟨e α, he₀', he₁', (hrot α).2.1, T, hval, hlie, hspherical, hmass, ?_⟩
  intro V _ _ _ _ hV μ hμ hlevel hsne
  exact original_principalSeries_level_two_bijective_of_real_compact_integral
    (EG := Mat) (EB := Tᵦ) (EK := Tₖ) («G» := G) (A := J → ℝ)
    B K M rfl hsq
    m typeAUpperTriangularLog hm hlog b k hfac hb hk (typeAMatrixPositiveRoots J)
    rot[e α] (hrot α).1 (hrot α).2.1 (hrot α).2.2.1 hperiod hpi hconj
    hV μ hμ hlevel ν η hs hsne T hval

end Langlands.RealCoveringGroups
