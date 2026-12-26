import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCTwoRowPetiteRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootNilradical

/-! # The prescribed normalized root rotations in compact symplectic coordinates -/

noncomputable section

open Matrix LieAlgebra LieModule
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "SMat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "Sp" => (Matrix.symplecticGroup ι ℝ : Type _)

variable {EG HG G EK HK K : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]

local notation "𝔤" => GroupLieAlgebra IG G
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ EG] [LieGroup IK ∞ K] [CompactSpace K] in
/-- Under the ambient exponential comparison, the matrix of a normalized
compact rotation is the exponential of the image of its generator.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem typeCPrescribedRootRotation_matrix_exponential
    (b : K →* G) (hb : ContMDiff IK IG ∞ b) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : SMat) =
      NormedSpace.exp (t • (d X : SMat)))
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (γ : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) b φ γ) (t : ℝ) :
    (e (b (γ t)) : SMat) = NormedSpace.exp (t • (d (normalizedRootGenerator φ) : SMat)) := by
  have hbase : b (γ t) = lieGroupExp (I := IG) (t • normalizedRootGenerator φ) := by
    have h := oneParameter_eq_lieGroupExp (I := IG) (γ := fun u ↦ b (γ u))
      (hb.comp hr.1) (by rw [hr.2.1, map_one])
      (fun s u ↦ (congrArg b (hr.2.2.1 s u)).trans (map_mul b _ _)) t
    exact h.trans (congrArg (fun Z : 𝔤 ↦ lieGroupExp (I := IG) (t • Z)) hr.2.2.2)
  rw [hbase, hde]

/-- The value at zero of a compact matrix exponential curve is the identity.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem symplecticCompactMatrixExponential_zero (η : ℝ → symplecticOrthogonalSubgroup ι)
    (Z : SMat) (he : ∀ t, (η t).val.val = NormedSpace.exp (t • Z)) : η 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change (η 0).val.val = 1
  rw [he, zero_smul, NormedSpace.exp_zero]

/-- The addition law of a compact matrix exponential curve follows from
commutation of scalar multiples of its generator.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem symplecticCompactMatrixExponential_add (η : ℝ → symplecticOrthogonalSubgroup ι)
    (Z : SMat) (he : ∀ t, (η t).val.val = NormedSpace.exp (t • Z)) (s t : ℝ) :
    η (s + t) = η s * η t := by
  let : CompleteSpace SMat := FiniteDimensional.complete ℝ SMat
  let : NormedAlgebra ℚ SMat := NormedAlgebra.restrictScalars ℚ ℝ SMat
  apply Subtype.ext
  apply Subtype.ext
  change (η (s + t)).val.val = (η s).val.val * (η t).val.val
  rw [he, he, he, add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl Z).smul_left s |>.smul_right t)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
omit [BoundarylessManifold IG G] [T2Space G] in
/-- The matrix of a normalized compact generator is a difference
of opposite root matrices with reciprocal coefficients.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem typeCNormalizedRootGenerator_eq_root_pair
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α φ) :
    ∃ (p q : ι ⊕ ι) (c : ℝ), p ≠ q ∧ c ≠ 0 ∧
      (d (normalizedRootGenerator φ) : SMat) =
        c • symplecticMatrixRootVector p q - c⁻¹ • symplecticMatrixRootVector q p := by
  let X := φ sl2E
  let Y := φ sl2F
  have ht : IsSl2Triple (φ sl2H) X Y := sl2Hom_imageTriple φ hφ.2.1
  have hX : X ∈ weightSpace 𝔤 (α.1 : a → ℝ) := hφ.2.2.2.1
  have hY : Y ∈ weightSpace 𝔤 (-(α.1 : a → ℝ)) :=
    original_normalizedRootHom_lower_weight a (mulAutDifferential θ hθ hθi)
      hneg (α.1 : a → ℝ) φ hX hφ.2.2.2.2.2
  have hXY : ⁅⁅X, Y⁆, X⁆ = (2 : ℝ) • X := by
    rw [ht.lie_e_f]
    exact ht.lie_h_e_smul ℝ
  obtain ⟨p, q, hpq, _, c, hc, he, hf⟩ :=
    exists_symplecticMatrixRootVector_of_opposite_pair a d hd α hX ht.e_ne_zero
      hY ht.f_ne_zero hXY
  refine ⟨p, q, c, hpq, hc, ?_⟩
  rw [normalizedRootGenerator_eq, map_sub]
  change (d X : SMat) - (d Y : SMat) = _
  rw [← he, ← hf]

omit [BoundarylessManifold IG G] [T2Space G] in
set_option maxHeartbeats 1300000 in
/-- When the two specified positions represent the prescribed root, the
whole projected compact rotation is the standard exponential with either
orientation of the parameter.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H ∈ a, (d H : SMat).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α φ)
    (η : ℝ → symplecticOrthogonalSubgroup ι)
    (hη : ∀ t, (η t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator φ) : SMat)))
    (p q : ι ⊕ ι) (hpq : p ≠ q)
    (hα : ∀ H : a, α.1 H =
      signedDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) p -
      signedDiagonalCoordinate (fun i ↦ (d H : SMat) (.inl i) (.inl i)) q) :
    let X := symplecticMatrixRootVector p q - symplecticMatrixRootVector q p
    (∀ t, (η t).val.val = NormedSpace.exp (t • X)) ∨
      (∀ t, (η t).val.val = NormedSpace.exp ((-t) • X)) := by
  let X := φ sl2E
  let Y := φ sl2F
  have ht : IsSl2Triple (φ sl2H) X Y := sl2Hom_imageTriple φ hφ.2.1
  have hX : X ∈ weightSpace 𝔤 (α.1 : a → ℝ) := hφ.2.2.2.1
  have hY : Y ∈ weightSpace 𝔤 (-(α.1 : a → ℝ)) :=
    original_normalizedRootHom_lower_weight a (mulAutDifferential θ hθ hθi)
      hneg (α.1 : a → ℝ) φ hX hφ.2.2.2.2.2
  have hXY : ⁅⁅X, Y⁆, X⁆ = (2 : ℝ) • X := by
    rw [ht.lie_e_f]
    exact ht.lie_h_e_smul ℝ
  obtain ⟨c, hc, he, hf⟩ := exists_symplecticMatrixRootVector_coefficients_at_positions
    a d hd α hX ht.e_ne_zero hY ht.f_ne_zero hXY p q hpq hα
  have hrot (t : ℝ) : (η t).val.val = NormedSpace.exp (t •
      (c • symplecticMatrixRootVector p q - c⁻¹ • symplecticMatrixRootVector q p)) := by
    rw [hη, normalizedRootGenerator_eq, map_sub]
    change NormedSpace.exp (t • ((d X : SMat) - (d Y : SMat))) = _
    rw [← he, ← hf]
  rcases symplecticCompactRoot_coefficient p q hpq η c hc hrot with rfl | rfl
  · exact Or.inl (fun t ↦ by simpa only [inv_one, one_smul] using hrot t)
  · refine Or.inr (fun t ↦ ?_)
    have h := hrot t
    simp only [inv_neg, inv_one, neg_smul, one_smul, neg_sub_neg] at h
    rw [neg_smul, ← smul_neg, neg_sub]
    exact h

section Realization

variable [LinearOrder ι]
  {EC HC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC}

local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "A" => symplecticDiagonalMatrixSubgroup ι
local notation "Sp₀" => (Matrix.symplecticGroup ι ℝ : Type _)
local notation "SMat₀" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

variable [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace HC ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup IC ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [CompactSpace ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The signed subset Weyl classes occur in the compact symplectic spherical
constituent set for the smooth projections of the prescribed normalized
root rotations.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents_of_matrix_exponential
    (j : ℕ) (hj : j ≤ Fintype.card ι)
    (hEntry : ∀ i l, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val i l))
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp ι ℝ)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H ∈ a, (d H : SMat₀).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC)
    (hη : ∀ α t, (η α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : SMat₀)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) :
    let T := (signedSubsetRepresentation (ι := ι) j).comp
      (typeCCompactWeylEquiv (ι := ι)).toMonoidHom
    ∃ hT : Representation.IsIrreducible T, weylTypeMk A KC (FDRep.of T) hT ∈
      petiteWeylConstituents A KC (fun α ↦ rootCompactGenerator (I := IC) (η α)
        (symplecticCompactMatrixExponential_zero (η α) _ (hη α)))
        (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) := by
  have h (α : a.root) := typeCNormalizedRootGenerator_eq_root_pair
    b d a hd θ hθ hθi hneg α (φ α) (hφ α)
  choose p q c hpq hc hZ using h
  exact signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents_of_normalizedRootExponentials
    j hj hEntry p q hpq η hs (fun α ↦ symplecticCompactMatrixExponential_zero (η α) _ (hη α))
    c hc (fun α t ↦ by rw [hη, hZ])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The positive-degree inflated two-row Weyl classes occur in the compact symplectic spherical
constituent set for the smooth projections of the prescribed normalized
root rotations.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem twoRowDeletionWeylType_mem_typeCSphericalPetiteWeylConstituents_of_matrix_exponential
    (k : ℕ) (hcard : 2 * (k + 1) ≤ Fintype.card ι)
    (hEntry : ∀ i l, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val i l))
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp ι ℝ)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hd : ∀ H ∈ a, (d H : SMat₀).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC)
    (hη : ∀ α t, (η α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : SMat₀)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IC ∞ (η α)) :
    let q := SemidirectProduct.rightHom.comp (typeCCompactWeylEquiv (ι := ι)).toMonoidHom
    let T := (twoRowDeletionKernel (ι := ι) k).toRepresentation.comp q
    ∃ hT : Representation.IsIrreducible T, weylTypeMk A KC (FDRep.of T) hT ∈
      petiteWeylConstituents A KC (fun α ↦ rootCompactGenerator (I := IC) (η α)
        (symplecticCompactMatrixExponential_zero (η α) _ (hη α)))
        (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) := by
  have h (α : a.root) := typeCNormalizedRootGenerator_eq_root_pair
    b d a hd θ hθ hθi hneg α (φ α) (hφ α)
  choose p q c hpq hc hZ using h
  exact twoRowDeletionWeylType_mem_typeCSphericalPetiteWeylConstituents
    k hcard hEntry η hs (fun α ↦ symplecticCompactMatrixExponential_zero (η α) _ (hη α))
    p q hpq c hc (fun α t ↦ by rw [hη, hZ])

end Realization

end Langlands.RealCoveringGroups
