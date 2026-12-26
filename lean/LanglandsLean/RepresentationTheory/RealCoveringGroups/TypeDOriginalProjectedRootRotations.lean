import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeDMatrixRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPrescribedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel

/-! # The projected rotations for the even orthogonal roots -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open LieAlgebra LieAlgebra.Orthogonal LieModule Module
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData

attribute [local instance] isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan LieRing.ofAssociativeRing

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- In the original paired coordinates the existing root evaluations are
exactly the signed sums on distinct coordinates.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeD_pairedRootWeights_iff
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    {r : ℕ} [IsKilling ℝ (typeD (Fin r) ℝ)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (x : a ≃ₗ[ℝ] (Fin r → ℝ)) :
    let a₀ : LieSubalgebra ℝ (typeD (Fin r) ℝ) := typeDDiagonalCartan
    ∀ (u : a.root ≃ a₀.root),
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H)))) →
      ∀ w : a → ℝ,
        (∃ α : a.root, ∀ H, α.1 H = w H) ↔
          ∃ (i j : Fin r), i ≠ j ∧ ∃ (s t : ℝ), (s = 1 ∨ s = -1) ∧
            (t = 1 ∨ t = -1) ∧ ∀ H, w H = s * x H i + t * x H j := by
  classical
  intro a₀ u hu w
  let P := IsKilling.rootSystem a₀
  let e := typeDDiagonalDualBasis (ι := Fin r)
  have he (i : Fin r) (H : a) : e i (typeDDiagonalLinearEquiv (-(x H))) = -(x H i) := by
    rw [typeDDiagonalDualBasis_apply]
    exact Matrix.diagonal_apply_eq _ _
  have hset : Set.range P.root = rootSetD e := range_root_typeDDiagonalCartan
  have hsign (z : ℝ) (hz : z = 1 ∨ z = -1) : -z = 1 ∨ -z = -1 := by
    rcases hz with rfl | rfl <;> simp
  constructor
  · rintro ⟨α, hα⟩
    have h : P.root (u α) ∈ rootSetD e := hset ▸ Set.mem_range_self (u α)
    obtain ⟨i, j, hij, s, t, hs, ht, h⟩ := h
    refine ⟨i, j, hij, -s, -t, hsign s hs, hsign t ht, fun H ↦ ?_⟩
    rw [← hα, hu]
    change P.root (u α) (typeDDiagonalLinearEquiv (-(x H))) = _
    rw [h]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [he i H, he j H, mul_neg, mul_neg, neg_mul, neg_mul]
  · rintro ⟨i, j, hij, s, t, hs, ht, h⟩
    have hm : (-s) • e i + (-t) • e j ∈ Set.range P.root := by
      rw [hset]
      exact ⟨i, j, hij, -s, -t, hsign s hs, hsign t ht, rfl⟩
    obtain ⟨β, hβ⟩ := hm
    refine ⟨u.symm β, fun H ↦ ?_⟩
    rw [hu, u.apply_symm_apply, h]
    change P.root β (typeDDiagonalLinearEquiv (-(x H))) = _
    rw [hβ]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [he i H, he j H]
    ring

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- The roots in the dual basis of the given split Cartan coordinates
form the standard type D root set.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_rootSetD_of_typeD_pairedRootWeights
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    {r : ℕ} [IsKilling ℝ (typeD (Fin r) ℝ)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (x : a ≃ₗ[ℝ] (Fin r → ℝ)) :
    let a₀ : LieSubalgebra ℝ (typeD (Fin r) ℝ) := typeDDiagonalCartan
    ∀ (u : a.root ≃ a₀.root),
      (∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H)))) →
      ∃ e : Basis (Fin r) ℝ (Dual ℝ a), (∀ i H, e i H = x H i) ∧
        Set.range (IsKilling.rootSystem a).root = rootSetD e := by
  classical
  intro a₀ u hu
  let P := IsKilling.rootSystem a
  let e := ((Pi.basisFun ℝ (Fin r)).map x.symm).dualBasis
  have he (i : Fin r) (H : a) : e i H = x H i := by
    simp [e, Pi.basisFun_repr]
  refine ⟨e, he, ?_⟩
  ext w
  have hw : w ∈ Set.range P.root ↔ ∃ α : a.root, ∀ H, α.1 H = w H := by
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨α, fun _ ↦ rfl⟩
    · rintro ⟨α, hα⟩
      exact ⟨α, LinearMap.ext hα⟩
  change w ∈ Set.range P.root ↔ w ∈ rootSetD e
  rw [hw, typeD_pairedRootWeights_iff a x u hu]
  constructor
  · rintro ⟨i, j, hij, s, t, hs, ht, h⟩
    exact ⟨i, j, hij, s, t, hs, ht, LinearMap.ext (fun H ↦ by
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he] using h H)⟩
  · rintro ⟨i, j, hij, s, t, hs, ht, rfl⟩
    exact ⟨i, j, hij, s, t, hs, ht, fun H ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he]⟩

end

open Matrix LieAlgebra LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeDDiagonalCartan isTriangularizable_typeDDiagonalCartan

variable {E X G C Z K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [TopologicalSpace Z]
  {IK : ModelWithCorners ℝ C Z}
  [Group K] [TopologicalSpace K] [ChartedSpace Z K] [LieGroup IK ∞ K] [CompactSpace K]
  {r : ℕ}

local notation "𝔤" => GroupLieAlgebra I G
local notation "J" => Fin r
local notation "U" => Fin (Fintype.card J - 2)
local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "A₀" => (typeDDiagonalCartan : LieSubalgebra ℝ (typeD J ℝ))
local notation "Kₘ" => (Matrix.specialOrthogonalGroup J ℝ × Matrix.specialOrthogonalGroup J ℝ)
local notation "embedding" => (Function.Embedding.refl J)

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Each prescribed projected rotation is a standard paired plane
rotation up to reversal. Both relative signs occur on the fixed plane.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem typeD_projectedCurves_and_reference_planes
    [IsKilling ℝ 𝔤] [IsKilling ℝ (typeD J ℝ)]
    (i : K →* G) (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := IK) a i θ hθ hθi α (φ α))
    (D : 𝔤 ≃ₗ⁅ℝ⁆ so' J J ℝ)
    (hDθ : ∀ X, (D (mulAutDifferential θ hθ hθi X) : M) = -(D X : M)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ H : a, (D (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal embedding (x H))
        (orthogonalProductSplitDiagonal embedding (x H))ᵀ 0)
    (u : a.root ≃ (A₀).root)
    (hu : ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H))))
    (q₀ : Fin 2 ⊕ U ≃ J) (η : a.root → ℝ → Kₘ)
    (hExp : ∀ α t, orthogonalProductBlockMatrix (η α t) =
      NormedSpace.exp (D (t • normalizedRootGenerator (φ α)) : M)) :
    (∀ α, ∃ (q : Fin 2 ⊕ U ≃ J) (d : ℝ), (d = 1 ∨ d = -1) ∧
      ((∀ t, η α t = orthogonalPairedPlaneRotation q q d t) ∨
        (∀ t, η α t = orthogonalPairedPlaneRotation q q d (-t)))) ∧
    ∀ d : ℝ, d = 1 ∨ d = -1 → ∃ α,
      (∀ t, η α t = orthogonalPairedPlaneRotation q₀ q₀ d t) ∨
        (∀ t, η α t = orthogonalPairedPlaneRotation q₀ q₀ d (-t)) := by
  classical
  have hcompare (α : a.root) (q : Fin 2 ⊕ U ≃ J)
      (s d : ℝ) (hs : s = 1 ∨ s = -1) (hd : d = 1 ∨ d = -1)
      (hroot : ∀ H : a, s * α.1 H = x H (q (.inl 0)) - d * x H (q (.inl 1))) :
      (∀ t, η α t = orthogonalPairedPlaneRotation q q d t) ∨
        (∀ t, η α t = orthogonalPairedPlaneRotation q q d (-t)) := by
    let b := decide (d = -1)
    have hα (H : a) : s * α.1 H =
        if b then x H (q (.inl 0)) + x H (q (.inl 1))
          else x H (q (.inl 0)) - x H (q (.inl 1)) := by
      rw [hroot]
      rcases hd with rfl | rfl <;> norm_num [b, sub_neg_eq_add]
    have h := IsNormalizedRootHom.matrixExp_eq_orthogonalLongPlaneRotations
      a θ hθ hθi hneg α (hφ α) D hDθ embedding x hx b q q (Function.Embedding.refl U)
      (fun _ ↦ rfl) (fun _ ↦ rfl) s hs hα
    have hb (t : ℝ) : (if b then -t else t) = d * t := by
      rcases hd with rfl | rfl <;> norm_num [b]
    rcases h with h | h
    · exact Or.inl (fun t ↦ orthogonalProductBlockMatrix_injective (by
        simpa only [hb, orthogonalPairedPlaneRotation] using (hExp α t).trans (h t)))
    · exact Or.inr (fun t ↦ orthogonalProductBlockMatrix_injective (by
        simpa only [hb, orthogonalPairedPlaneRotation] using (hExp α t).trans (h t)))
  constructor
  · intro α
    obtain ⟨i₁, i₂, hne, s, t, hs, ht, hroot⟩ :=
      (typeD_pairedRootWeights_iff a x u hu (α.1 : a → ℝ)).mp ⟨α, fun _ ↦ rfl⟩
    obtain ⟨q, hq₁, hq₂⟩ := exists_typeA_planeIndexEquiv i₁ i₂ hne
    let d := -(s * t)
    have hd : d = 1 ∨ d = -1 := by
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [d]
    refine ⟨q, d, hd, hcompare α q s d hs hd (fun H ↦ ?_)⟩
    rw [hroot, hq₁, hq₂]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> ring
  · intro d hd
    let i₁ := q₀ (.inl 0)
    let i₂ := q₀ (.inl 1)
    have hne : i₁ ≠ i₂ := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
      (Sum.inl.inj (q₀.injective h))
    have hd' : -d = 1 ∨ -d = -1 := by
      rcases hd with rfl | rfl <;> simp
    obtain ⟨α, hα⟩ :=
      (typeD_pairedRootWeights_iff a x u hu (fun H ↦ x H i₁ - d * x H i₂)).mpr
        ⟨i₁, i₂, hne, 1, -d, Or.inl rfl, hd', fun H ↦ by ring⟩
    exact ⟨α, hcompare α q₀ 1 d (Or.inl rfl) hd (fun H ↦ by rw [one_mul, hα])⟩

end Langlands.RealCoveringGroups
