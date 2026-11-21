import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactRankOneBijection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalAdjacentIntertwiner

/-! # The original spherical adjacent operator at nonsingular real parameters -/

noncomputable section

open Matrix MeasureTheory Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J L : Type*} [Fintype J] [LinearOrder J] [Fintype L] [DecidableEq L]

local notation "Mat" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "M" => ((B) ⊓ (K) : Subgroup G)
local notation "C" => (B).comap (K).subtype
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "Tᵦ" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (id : J → J))
local notation "Tₖ" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ))
local notation "Iₖ" => 𝓘(ℝ, Tₖ)
local notation "κ" =>
  ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
    (typeASpecialOrthogonalToDeterminantKernel (J := J)))
local notation "rot[" e "]" => (fun t ↦ κ (typeACompactPlaneRotation (e) t))
local notation "P[" ν "]" =>
  normalizedPrincipalSeries Iₘ B K (1 : B →* ↥M) typeAUpperTriangularLog
    (Representation.trivial ℂ ↥M ℂ) (typeAMatrixPositiveRoots J) (ν)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3100000 in
/-- The actual scalar principal-series intertwiner with the indicated
rank-one integral is an isomorphism at a positive nonodd parameter.

Blueprint: unitary_shimura.type_a_compact_rank_one_bijection
-/
theorem bijective_typeASphericalIntertwiner_of_not_odd
    (o : J) (e : Fin 2 ⊕ L ≃ J) (ν η : (J → ℝ) →ₗ[ℝ] ℂ)
    {s : ℝ} (hs : 0 < s) (hodd : ∀ j : ℕ, s ≠ 2 * (j : ℝ) + 1)
    (T : (P[ν]).toRepresentation.IntertwiningMap (P[η]).toRepresentation)
    (hT : ∀ (f : (P[ν]).toSubmodule) (u : K), (T f).val.val (u : G) =
      ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) *
        f.val.val ((rot[e] t * u : K) : G)) : Function.Bijective T := by
  let := typeAUpperTriangularChartedSpace (J := J)
  let := lieGroup_typeAUpperTriangular (J := J)
  let := typeAOrthogonalChartedSpace o
  let := lieGroup_typeAOrthogonal o
  let := finite_typeATriangularOrthogonalInf (J := J)
  let m : B →* ↥M := 1
  have hm : Continuous m := continuous_const
  obtain ⟨b, k, hb, hk, hfac⟩ := exists_typeASmoothTriangularOrthogonalFactors o
  have he := exists_original_common_compact_principalSeries_realization
    (EG := Mat) (EB := Tᵦ) (EK := Tₖ) («G» := G) (A := J → ℝ)
    B K M rfl (sq_typeATriangularOrthogonalInf (J := J)) m typeAUpperTriangularLog hm
    (contMDiff_typeAUpperTriangularLog (J := J)) b k hfac hb hk (typeAMatrixPositiveRoots J)
  obtain ⟨eν, hν, _⟩ := he ν
  obtain ⟨eη, hη, _⟩ := he η
  have hr : ContMDiff 𝓘(ℝ, ℝ) Iₖ ∞ rot[e] :=
    (contMDiff_typeASpecialOrthogonal_inclusion o).comp
      (contMDiff_typeACompactPlaneRotation_cayley e)
  have hzero : rot[e] 0 = 1 := by
    change κ (typeACompactPlaneRotation e 0) = 1
    rw [typeACompactPlaneRotation_zero, map_one]
  have hadd (x y : ℝ) : rot[e] (x + y) = rot[e] x * rot[e] y := by
    change κ (typeACompactPlaneRotation e (x + y)) =
      κ (typeACompactPlaneRotation e x) * κ (typeACompactPlaneRotation e y)
    rw [typeACompactPlaneRotation_add, map_mul]
  have hperiod : rot[e] (2 * Real.pi) = 1 := by
    change κ (typeACompactPlaneRotation e (2 * Real.pi)) = 1
    rw [typeACompactPlaneRotation_two_pi, map_one]
  have hpi : rot[e] Real.pi ∈ C := typeAPlaneRotation_pi_mem_upperTriangular e
  have hconj (x : C) :
      (∀ t : ℝ, rot[e] t * (x : K) = (x : K) * rot[e] t) ∨
      (∀ t : ℝ, rot[e] t * (x : K) = (x : K) * rot[e] (-t)) := by
    by_cases hx : (x.val.val.val : Mat) (e (.inl 0)) (e (.inl 0)) =
        (x.val.val.val : Mat) (e (.inl 1)) (e (.inl 1))
    · exact Or.inl fun t ↦ by
        simpa only [if_pos hx] using typeAPlaneRotation_mul_diagonalSign e x t
    · exact Or.inr fun t ↦ by
        simpa only [if_neg hx] using typeAPlaneRotation_mul_diagonalSign e x t
  obtain ⟨S, hS, _, _⟩ := exists_compact_realSineKernel_intertwiner Iₖ C rot[e] hr.continuous
    hadd hpi hconj hs
  have hSb := compact_realSineKernel_bijective_of_not_odd Iₖ C rot[e] hr hzero hadd hperiod hpi
    hs hodd S hS
  have hcomm (f : (P[ν]).toSubmodule) : eη (T f) = S (eν f) := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    rw [hη, hT, hS]
    simp only [hν]
  constructor
  · intro f g heq
    apply eν.injective
    apply hSb.injective
    exact (hcomm f).symm.trans ((congrArg eη heq).trans (hcomm g))
  · intro g
    obtain ⟨a, ha⟩ := hSb.surjective (eη g)
    obtain ⟨f, hf⟩ := eν.surjective a
    refine ⟨f, eη.injective ?_⟩
    change eν f = a at hf
    exact (hcomm f).trans ((congrArg S hf).trans ha)

end Langlands.RealCoveringGroups
