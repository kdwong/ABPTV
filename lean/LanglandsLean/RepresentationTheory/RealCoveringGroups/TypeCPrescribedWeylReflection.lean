import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedMatrixQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSignedWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCWeylCoordinateClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedPhaseWeights

/-! # The Weyl classes of prescribed type C quarter rotations -/

noncomputable section

open Matrix LieAlgebra LieModule Module
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {EG HG G EK HK K : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local notation "𝔤" => GroupLieAlgebra IG G

local instance : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "R" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ
local notation "KC" => symplecticOrthogonalSubgroup J
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "N" => (KC ⊓ Subgroup.normalizer (A : Set Sp) : Subgroup Sp)
local notation "W" => ↥N ⧸ Subgroup.subgroupOf A N
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ KC)

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
omit [BoundarylessManifold IG G] [T2Space G] in
private theorem typeC_prescribedQuarter_diagonal_intertwines
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α φ)
    (X : a) :
    let P := IsKilling.rootSystem a
    let g : R := NormedSpace.exp ((Real.pi / 2) • (d (normalizedRootGenerator φ) : R))
    g * (d X : R) = (d (P.coreflection α X : a) : R) * g := by
  let P := IsKilling.rootSystem a
  let D : 𝔤 →ₗ⁅ℝ⁆ R := (LieSubalgebra.incl 𝔰𝔭).comp d.toLieHom
  let H := D (φ sl2H)
  let E := D (φ sl2E)
  let F := D (φ sl2F)
  let Z := D (normalizedRootGenerator φ)
  have hZ : Z = E - F := by
    dsimp [Z, E, F]
    rw [normalizedRootGenerator_eq, map_sub]
  let t : ℝ := Real.pi / 2
  let : CompleteSpace R := FiniteDimensional.complete ℝ _
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
  have ht := sl2Hom_imageTriple φ hφ.2.1
  have hEF : ⁅E, F⁆ = H := by
    change ⁅D (φ sl2E), D (φ sl2F)⁆ = D (φ sl2H)
    rw [← D.map_lie, ht.lie_e_f]
  have hHE : ⁅H, E⁆ = (2 : ℝ) • E := by
    change ⁅D (φ sl2H), D (φ sl2E)⁆ = _
    rw [← D.map_lie, ht.lie_h_e_smul ℝ, map_smul]
  have hHF : ⁅H, F⁆ = (-2 : ℝ) • F := by
    change ⁅D (φ sl2H), D (φ sl2F)⁆ = _
    rw [← D.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]
    simp only [F, neg_smul, two_smul]
  have hXF : φ sl2F ∈ weightSpace 𝔤 (-(α.1 : a → ℝ)) :=
    original_normalizedRootHom_lower_weight a (mulAutDifferential θ hθ hθi)
      hneg (α.1 : a → ℝ) φ hφ.2.2.2.1 hφ.2.2.2.2.2
  have hxe : ⁅D X, E⁆ = α.1 X • E := by
    have h : ⁅(X : 𝔤), φ sl2E⁆ = α.1 X • φ sl2E :=
      (mem_weightSpace _ _).mp hφ.2.2.2.1 X
    change ⁅D X, D (φ sl2E)⁆ = _
    rw [← D.map_lie, h, map_smul]
  have hxf : ⁅D X, F⁆ = (-α.1 X) • F := by
    have h : ⁅(X : 𝔤), φ sl2F⁆ = (-α.1 X) • φ sl2F :=
      (mem_weightSpace _ _).mp hXF X
    change ⁅D X, D (φ sl2F)⁆ = _
    rw [← D.map_lie, h, map_smul]
  have hc : φ sl2H = ((P.coroot α : a) : 𝔤) :=
    cartan_root_hom_H_eq_coroot a (mulAutDifferential θ hθ hθi) hneg α φ
      hφ.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2
  have hcore : D (P.coreflection α X : a) = D X - α.1 X • H := by
    rw [P.coreflection_apply]
    change D ((X : 𝔤) - α.1 X • ((P.coroot α : a) : 𝔤)) = _
    rw [map_sub, map_smul, ← hc]
  have hq : NormedSpace.exp (t • Z) * D X * NormedSpace.exp ((-t) • Z) =
      D (P.coreflection α X : a) := by
    rw [hZ, hcore]
    exact exp_quarter_conj_eq_of_sl2 H E F (D X) (α.1 X) hEF hHE hHF hxe hxf
  have hinv : NormedSpace.exp ((-t) • Z) * NormedSpace.exp (t • Z) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl Z).smul_left (-t) |>.smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  change NormedSpace.exp (t • Z) * D X =
    D (P.coreflection α X : a) * NormedSpace.exp (t • Z)
  rw [← hq, Matrix.mul_assoc (NormedSpace.exp (t • Z) * D X), hinv, Matrix.mul_one]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The compact quotient of the diagonal symplectic normalizer has a Weyl
group identification sending each projected prescribed quarter rotation
to its root reflection.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem exists_typeC_prescribedQuarter_weylEquiv_of_matrix_exponential
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R))) :
    let P := IsKilling.rootSystem a
    ∃ (u : Basis J ℝ (Dual ℝ a)) (hroots : Set.range P.root = Langlands.RootData.rootSetC u)
      (q : a.root → N),
      (∀ i (X : a), u i X = (d X : R) (.inl i) (.inl i)) ∧
      (∀ α, iN (q α) = η α (Real.pi / 2)) ∧
      ∀ α, ((typeCCompactWeylEquiv (ι := J)).trans
        (signedPermutationWeylEquiv_of_rootSetC P u hroots)) (QuotientGroup.mk (q α)) =
        RootPairing.weylGroup.ofIdx P α := by
  let P := IsKilling.rootSystem a
  obtain ⟨u, hu, hroots⟩ := exists_rootSetC_of_symplecticLieEquiv a d hdiag
  let w₀ := signedPermutationWeylEquiv_of_rootSetC P u hroots
  let t := Real.pi / 2
  have hrot (α : a.root) (X : a) :
      (η α t).val.val * (d X : R) = (d (P.coreflection α X : a) : R) * (η α t).val.val := by
    rw [hη]
    exact typeC_prescribedQuarter_diagonal_intertwines b d a θ hθ hθi hneg α (φ α) (hφ α) X
  obtain ⟨x, hx⟩ := exists_injective_symplecticDiagonalCoordinate (ι := J)
  let Y : 𝔰𝔭 := ⟨diagonal (symplecticDiagonalCoordinate x), diagonal_symplectic_mem x⟩
  let X : a := ⟨d.symm Y, (hdiag _).mpr (by rw [d.apply_symm_apply]; exact isDiag_diagonal _)⟩
  have hdX : (d X : R) = diagonal (symplecticDiagonalCoordinate x) := by
    change (d (d.symm Y) : R) = _
    rw [d.apply_symm_apply]
  have hn (α : a.root) : (η α t).val ∈ Subgroup.normalizer (A : Set Sp) := by
    let U := P.coreflection α X
    have hU := diagonal_eq_symplecticDiagonalCoordinate (d U) ((hdiag U).mp U.property)
    have hUU : P.coreflection α U = X := by
      have htwo : α.1 (P.coroot α) = 2 := P.root_coroot_two α
      dsimp only [U]
      rw [P.coreflection_apply, P.coreflection_apply]
      change X - α.1 X • P.coroot α -
        α.1 (X - α.1 X • P.coroot α) • P.coroot α = X
      simp only [map_sub, map_smul, smul_eq_mul, htwo]
      module
    have h := hrot α U
    rw [hUU, hdX, hU] at h
    exact mem_typeCCompactNormalizer_of_diagonal_intertwines (η α t) _ _ hx h.symm
  let q (α : a.root) : N := ⟨(η α t).val, (η α t).property, hn α⟩
  have hq (α : a.root) : iN (q α) = η α t := Subtype.ext rfl
  refine ⟨u, hroots, q, hu, hq, fun α ↦ ?_⟩
  let s := typeCCompactNormalizerSignedPermutation (q α)
  let T := P.coreflection α
  have hT (Y : a) (i : J) :
      u i (T Y) = ((s.left i : ℤ) : ℝ) * u (s.right.symm i) Y := by
    let y (j : J) := u j Y
    let y' (j : J) := u j (T Y)
    have hdY : (d Y : R) = diagonal (symplecticDiagonalCoordinate y) := by
      simp only [y, hu]
      exact diagonal_eq_symplecticDiagonalCoordinate (d Y) ((hdiag Y).mp Y.property)
    have hdY' : (d (T Y) : R) = diagonal (symplecticDiagonalCoordinate y') := by
      simp only [y', hu]
      exact diagonal_eq_symplecticDiagonalCoordinate (d (T Y)) ((hdiag (T Y)).mp (T Y).property)
    have h1 := typeCCompactNormalizer_diagonal_intertwines (q α) y
    change (η α t).val.val * diagonal (symplecticDiagonalCoordinate y) =
      diagonal (symplecticDiagonalCoordinate (signedCoordinateRepresentation s y)) * (η α t).val.val at h1
    have h2 := hrot α Y
    change _ = (d (T Y) : R) * _ at h2
    rw [hdY, hdY'] at h2
    have h3 := congrArg (fun B : R ↦ B * (η α t).val.valᵀ) (h2.symm.trans h1)
    have ho := (Matrix.mem_orthogonalGroup_iff (J ⊕ J) ℝ).mp (η α t).property
    simp only [Matrix.mul_assoc, ho, Matrix.mul_one] at h3
    have hi := congrArg (fun B : R ↦ B (.inl i) (.inl i)) h3
    simpa only [Matrix.diagonal_apply_eq, symplecticDiagonalCoordinate,
      signedCoordinateRepresentation_apply, y, y'] using hi
  change w₀ (typeCCompactWeylEquiv (QuotientGroup.mk (q α))) = RootPairing.weylGroup.ofIdx P α
  rw [typeCCompactWeylEquiv_mk]
  change w₀ s = RootPairing.weylGroup.ofIdx P α
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  rw [signedPermutationWeylEquiv_of_rootSetC_weight]
  change signedBasisLinearEquiv u s = (RootPairing.Equiv.reflection P α).weightEquiv
  rw [RootPairing.Equiv.reflection_weightEquiv]
  apply LinearEquiv.toLinearMap_inj.mp
  apply u.ext
  intro i
  apply LinearMap.ext
  intro Y
  obtain ⟨Y', rfl⟩ := T.surjective Y
  change signedBasisLinearEquiv u s (u i) (T Y') = P.reflection α (u i) (T Y')
  have hpair : α.1 (P.coroot α) = 2 := P.root_coroot_two α
  have href : P.reflection α (u i) (T Y') = u i Y' := by
    change P.reflection α (u i) (P.coreflection α Y') = _
    rw [P.reflection_apply, P.coreflection_apply]
    change (u i - (u i (P.coroot α)) • (α.1 : a →ₗ[ℝ] ℝ))
      (Y' - α.1 Y' • P.coroot α) = _
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul,
      Weight.toLinear_apply, hpair]
    ring
  rw [href, signedBasisLinearEquiv_apply_basis, LinearMap.smul_apply, smul_eq_mul, hT]
  rw [s.right.symm_apply_apply, ← mul_assoc]
  rcases Int.units_eq_one_or (s.left (s.right i)) with h | h <;> simp [h]

set_option backward.isDefEq.respectTransparency false in
/-- The compact quotient of the diagonal symplectic normalizer has a Weyl
group identification sending each projected prescribed quarter rotation
to its root reflection.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem exists_typeC_prescribedQuarter_weylEquiv
    (b : K →* G) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : R) =
      NormedSpace.exp (t • (d X : R)))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K) (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) b (φ α) (γ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val = e (b (γ α t))) :
    let P := IsKilling.rootSystem a
    ∃ (u : Basis J ℝ (Dual ℝ a)) (hroots : Set.range P.root = Langlands.RootData.rootSetC u)
      (q : a.root → N),
      (∀ i (X : a), u i X = (d X : R) (.inl i) (.inl i)) ∧
      (∀ α, iN (q α) = η α (Real.pi / 2)) ∧
      ∀ α, ((typeCCompactWeylEquiv (ι := J)).trans
        (signedPermutationWeylEquiv_of_rootSetC P u hroots)) (QuotientGroup.mk (q α)) =
        RootPairing.weylGroup.ofIdx P α := by
  apply exists_typeC_prescribedQuarter_weylEquiv_of_matrix_exponential
    b d a hdiag θ hθ hθi hneg φ hφ η
  intro α t
  rw [hη]
  exact typeCPrescribedRootRotation_matrix_exponential b (hφ α).1 e d hde (φ α) (γ α) (hr α) t

section Spherical

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- In the positive-rank diagonal symplectic setting, every irreducible
spherical petite constituent is Weyl-petite under the compact Weyl
identification furnished by the projected prescribed rotations.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem exists_typeC_sphericalPetite_subset_WeylPetite_of_matrix_exponential
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val.val = NormedSpace.exp
      (t • (d (normalizedRootGenerator (φ α)) : R)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (η α)) :
    let P := IsKilling.rootSystem a
    ∃ (u : Basis J ℝ (Dual ℝ a)) (hroots : Set.range P.root = Langlands.RootData.rootSetC u)
      (B : P.Base) (s : B.support ≃ J),
      (∀ i j, B.cartanMatrix i j = CartanMatrix.C (n + 1) (s i) (s j)) ∧
      (∀ i : B.support, P.root i =
        if ((s i : J) : ℕ) + 1 < n + 1 then u (s i) - u (Order.succ (s i)) else u (s i) + u (s i)) ∧
      let w := (typeCCompactWeylEquiv (ι := J)).trans (signedPermutationWeylEquiv_of_rootSetC P u hroots)
      (∀ α, ∃ q : N, iN q = η α (Real.pi / 2) ∧
        w (QuotientGroup.mk q) = RootPairing.weylGroup.ofIdx P α) ∧
      ∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
        weylTypeMk A KC σ hσ ∈ petiteWeylConstituents A KC
          (fun α ↦ rootCompactGenerator (I := I) (η α) (symplecticCompactMatrixExponential_zero (η α) _ (hη α)))
          (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) →
        IsPetiteWeylRepresentation P B (σ.ρ.comp w.symm.toMonoidHom) := by
  let P := IsKilling.rootSystem a
  obtain ⟨u, hroots, q, hu, hq, hw⟩ := exists_typeC_prescribedQuarter_weylEquiv_of_matrix_exponential
    b d a hdiag θ hθ hθi hneg φ hφ η hη
  let w := (typeCCompactWeylEquiv (ι := J)).trans (signedPermutationWeylEquiv_of_rootSetC P u hroots)
  let : Finite ℤˣ := Finite.of_surjective (fun b : Bool ↦ if b then -1 else 1) (fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩)
  let : Finite (SignedPermutation J) :=
    Finite.of_equiv ((J → ℤˣ) × Equiv.Perm J) SemidirectProduct.equivProd.symm
  let : Finite P.weylGroup :=
    Finite.of_equiv (SignedPermutation J) ((typeCCompactWeylEquiv (ι := J)).symm.trans w).toEquiv
  let : Finite ↥(A ⊓ KC) := finite_typeCCompactCartanIntersection
  let m := (normalizerCartanIntersectionEquiv A KC).trans (MulEquiv.subgroupCongr (inf_comm KC A))
  let : Finite ↥(Subgroup.subgroupOf A N) := Finite.of_equiv ↥(A ⊓ KC) m.symm.toEquiv
  let : Fintype ↥(Subgroup.subgroupOf A N) := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥(Subgroup.subgroupOf A N) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h0 (α : a.root) : η α 0 = 1 :=
    symplecticCompactMatrixExponential_zero (η α) _ (hη α)
  obtain ⟨hG2, B, s, hcart, hcoord, hx⟩ := exists_typeC_base_prescribed_quarter_exclusion_of_matrix_exponential
    hEntry b d a hdiag θ hθ hθi hneg φ hφ η hη hs h0
  let := hG2
  refine ⟨u, hroots, B, s, hcart, ?_, fun α ↦ ⟨q α, hq α, hw α⟩, fun σ hσ hmem ↦ ?_⟩
  · intro i
    apply LinearMap.ext
    intro X
    split_ifs with hi
    · simpa only [if_pos hi, LinearMap.sub_apply, hu, IsKilling.rootSystem_root_apply,
        Weight.toLinear_apply] using hcoord i X
    · simpa only [if_neg hi, LinearMap.add_apply, hu, IsKilling.rootSystem_root_apply,
        Weight.toLinear_apply] using hcoord i X
  · apply isPetiteWeylRepresentation_of_mem_sphericalPetite_of_quarter_exclusion
      P A KC B w η h0 q hq hw _ σ hσ hmem
    intro i hi j hj hij μ hμ hl v hvi hvj
    let : Module ℝ μ := Module.restrictScalars ℝ ℂ μ
    let : IsScalarTower ℝ ℂ μ := IsScalarTower.restrictScalars ℝ ℂ μ
    exact hx μ (inferInstance : Module.Finite ℂ μ) μ.ρ hμ hl ⟨i, hi⟩ ⟨j, hj⟩ hij v hvi hvj

set_option backward.isDefEq.respectTransparency false in
/-- In the positive-rank diagonal symplectic setting, every irreducible
spherical petite constituent is Weyl-petite under the compact Weyl
identification furnished by the projected prescribed rotations.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem exists_typeC_sphericalPetite_subset_WeylPetite
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : R) =
      NormedSpace.exp (t • (d X : R)))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K) (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) b (φ α) (γ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val = e (b (γ α t)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (η α)) :
    let P := IsKilling.rootSystem a
    ∃ (u : Basis J ℝ (Dual ℝ a)) (hroots : Set.range P.root = Langlands.RootData.rootSetC u)
      (B : P.Base) (s : B.support ≃ J),
      (∀ i j, B.cartanMatrix i j = CartanMatrix.C (n + 1) (s i) (s j)) ∧
      (∀ i : B.support, P.root i =
        if ((s i : J) : ℕ) + 1 < n + 1 then u (s i) - u (Order.succ (s i)) else u (s i) + u (s i)) ∧
      let w := (typeCCompactWeylEquiv (ι := J)).trans (signedPermutationWeylEquiv_of_rootSetC P u hroots)
      ∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
        weylTypeMk A KC σ hσ ∈ petiteWeylConstituents A KC
          (fun α ↦ rootCompactGenerator (I := I) (η α) (by
            apply Subtype.ext
            change (η α 0).val = (1 : Sp)
            rw [hη, (hr α).2.1, map_one, map_one]))
          (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) →
        IsPetiteWeylRepresentation P B (σ.ρ.comp w.symm.toMonoidHom) := by
  have he (α : a.root) (t : ℝ) : (η α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R)) := by
    rw [hη]
    exact typeCPrescribedRootRotation_matrix_exponential b (hφ α).1 e d hde (φ α) (γ α) (hr α) t
  obtain ⟨u, hroots, B, s, hcart, hcoord, _, hsub⟩ :=
    exists_typeC_sphericalPetite_subset_WeylPetite_of_matrix_exponential
      hEntry b d a hdiag θ hθ hθi hneg φ hφ η he hs
  exact ⟨u, hroots, B, s, hcart, hcoord, hsub⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))] in
private theorem typeC_weyl_occurs_of_equiv
    {ι : Type*} (Z : ι → GroupLieAlgebra I ↥KC)
    (σ τ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ) (hτ : Representation.IsIrreducible τ.ρ)
    (f : Representation.Equiv σ.ρ τ.ρ)
    (h : weylTypeMk A KC τ hτ ∈ petiteWeylConstituents A KC Z
      (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC)) :
    weylTypeMk A KC σ hσ ∈ petiteWeylConstituents A KC Z
      (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) := by
  let δ := Representation.trivial ℂ ↥(A ⊓ KC) ℂ
  obtain ⟨μ, hμ, hμi, hp, g, hg⟩ := (weylTypeMk_mem_petiteWeylConstituents_iff A KC Z δ
    (trivial_comp_cartan_inclusion A KC) τ hτ).mp h
  exact (weylTypeMk_mem_petiteWeylConstituents_iff A KC Z δ
    (trivial_comp_cartan_inclusion A KC) σ hσ).mpr
      ⟨μ, hμ, hμi, hp, g.comp f.toIntertwiningMap, hg.comp f.injective⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- In positive-rank diagonal symplectic coordinates, the spherical
petite constituents are exactly the irreducible petite Weyl types.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem exists_typeC_sphericalPetite_eq_WeylPetite_of_matrix_exponential
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val.val = NormedSpace.exp
      (t • (d (normalizedRootGenerator (φ α)) : R)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (η α)) :
    let P := IsKilling.rootSystem a
    ∃ (w : W ≃* P.weylGroup) (B : P.Base), TauCeti.HasCartanType P B (.C (n + 1)) ∧
      (∀ α, ∃ q : N, iN q = η α (Real.pi / 2) ∧
        w (QuotientGroup.mk q) = RootPairing.weylGroup.ofIdx P α) ∧
      ∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
        weylTypeMk A KC σ hσ ∈ petiteWeylConstituents A KC
          (fun α ↦ rootCompactGenerator (I := I) (η α) (symplecticCompactMatrixExponential_zero (η α) _ (hη α)))
          (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) ↔
        IsPetiteWeylRepresentation P B (σ.ρ.comp w.symm.toMonoidHom) := by
  let P := IsKilling.rootSystem a
  obtain ⟨u, hroots, B, s, hcart, hcoord, hquarter, hforward⟩ :=
    exists_typeC_sphericalPetite_subset_WeylPetite_of_matrix_exponential
      hEntry b d a hdiag θ hθ hθi hneg φ hφ η hη hs
  let k := typeCCompactWeylEquiv (ι := J)
  let q := signedPermutationWeylEquiv_of_rootSetC P u hroots
  let w := k.trans q
  let Z (α : a.root) := rootCompactGenerator (I := I) (η α) (symplecticCompactMatrixExponential_zero (η α) _ (hη α))
  refine ⟨w, B, ⟨s, hcart⟩, hquarter, fun σ hσ ↦ ⟨hforward σ hσ, ?_⟩⟩
  intro hpet
  let ρ := σ.ρ.comp w.symm.toMonoidHom
  let : Representation.IsIrreducible ρ :=
    (irreducible_comp_surjective_iff w.symm.toMonoidHom w.symm.surjective σ.ρ).mpr hσ
  have heval (x : W) : w.symm (q (k x)) = x := w.symm_apply_apply x
  have restr {V : Type} [AddCommGroup V] [Module ℂ V]
      {τ : Representation ℂ (SignedPermutation J) V}
      (f : Representation.Equiv (ρ.comp q.toMonoidHom) τ) :
      Representation.Equiv σ.ρ (τ.comp k.toMonoidHom) :=
    { f.toLinearEquiv with
      isIntertwining' := fun x ↦ by
        have h := f.isIntertwining' (k x)
        change f.toLinearMap.comp (σ.ρ (w.symm (q (k x)))) =
          (τ (k x)).comp f.toLinearMap at h
        rw [heval x] at h
        exact h }
  have hd (X : 𝔤) (hX : X ∈ a) : (d X : R).IsDiag := (hdiag X).mp hX
  rcases petiteWeylRepresentation_typeC_in_coordinates u hroots s hcart hcoord hpet with
    hf | ⟨j, hj, hf⟩ | ⟨j, hj, hf⟩
  · obtain ⟨f⟩ := hf
    exact typeC_weyl_occurs_of_equiv Z σ
      (FDRep.of (Representation.trivial ℂ W ℂ)) hσ trivialComplexRepresentation_irreducible
      (restr f) (trivialWeylType_mem_sphericalPetiteWeylConstituents A KC Z)
  · obtain ⟨f⟩ := hf
    obtain ⟨hτ, h⟩ := twoRowDeletionWeylType_mem_typeCSphericalPetiteWeylConstituents_of_matrix_exponential
      j (by simpa only [Fintype.card_fin] using hj) hEntry b d a hd θ hθ hθi hneg φ hφ η hη hs
    exact typeC_weyl_occurs_of_equiv Z σ _ hσ hτ (restr f) h
  · obtain ⟨f⟩ := hf
    obtain ⟨hτ, h⟩ := signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents_of_matrix_exponential
      j (by simpa only [Fintype.card_fin] using hj) hEntry b d a hd θ hθ hθi hneg φ hφ η hη hs
    exact typeC_weyl_occurs_of_equiv Z σ _ hσ hτ (restr f) h

set_option backward.isDefEq.respectTransparency false in
/-- In positive-rank diagonal symplectic coordinates, the spherical
petite constituents are exactly the irreducible petite Weyl types.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem exists_typeC_sphericalPetite_eq_WeylPetite
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : R) =
      NormedSpace.exp (t • (d X : R)))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K) (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) b (φ α) (γ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val = e (b (γ α t)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (η α)) :
    let P := IsKilling.rootSystem a
    ∃ (w : W ≃* P.weylGroup) (B : P.Base), TauCeti.HasCartanType P B (.C (n + 1)) ∧
      ∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
        weylTypeMk A KC σ hσ ∈ petiteWeylConstituents A KC
          (fun α ↦ rootCompactGenerator (I := I) (η α) (by
            apply Subtype.ext
            change (η α 0).val = (1 : Sp)
            rw [hη, (hr α).2.1, map_one, map_one]))
          (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) ↔
        IsPetiteWeylRepresentation P B (σ.ρ.comp w.symm.toMonoidHom) := by
  have he (α : a.root) (t : ℝ) : (η α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R)) := by
    rw [hη]
    exact typeCPrescribedRootRotation_matrix_exponential b (hφ α).1 e d hde (φ α) (γ α) (hr α) t
  obtain ⟨w, B, hB, _, hEq⟩ := exists_typeC_sphericalPetite_eq_WeylPetite_of_matrix_exponential
    hEntry b d a hdiag θ hθ hθi hneg φ hφ η he hs
  exact ⟨w, B, hB, hEq⟩

local instance typeCPrescribedWeylCompactRealModule (μ : FDRep ℂ KC) : Module ℝ μ :=
  Module.restrictScalars ℝ ℂ μ

local instance typeCPrescribedWeylCompactScalarTower (μ : FDRep ℂ KC) : IsScalarTower ℝ ℂ μ :=
  IsScalarTower.restrictScalars ℝ ℂ μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- For the prescribed positive-rank diagonal symplectic family, the same Weyl
identification gives the equality of spherical petite constituents and the
irreducibility and petiteness of each spherical petite compact multiplicity.

Blueprint: unitary_shimura.type_c_spherical_multiplicity_from_table
-/
theorem exists_typeC_sphericalPetite_eq_WeylPetite_and_individual_of_matrix_exponential
    [ConnectedSpace ↥KC] [IsTopologicalGroup ↥KC]
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val.val = NormedSpace.exp
      (t • (d (normalizedRootGenerator (φ α)) : R)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (η α)) :
    let P := IsKilling.rootSystem a
    let Z (α : a.root) := rootCompactGenerator (I := I) (η α) (symplecticCompactMatrixExponential_zero (η α) _ (hη α))
    let δ := Representation.trivial ℂ ↥(A ⊓ KC) ℂ
    let hδ := trivial_comp_cartan_inclusion A KC
    ∃ (w : W ≃* P.weylGroup) (B : P.Base), TauCeti.HasCartanType P B (.C (n + 1)) ∧
      (∀ α, ∃ q : N, iN q = η α (Real.pi / 2) ∧
        w (QuotientGroup.mk q) = RootPairing.weylGroup.ofIdx P α) ∧
      (∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
        weylTypeMk A KC σ hσ ∈ petiteWeylConstituents A KC Z δ hδ ↔
          IsPetiteWeylRepresentation P B (σ.ρ.comp w.symm.toMonoidHom)) ∧
      ∀ (μ : FDRep ℂ KC)
        (hμ : IsSmoothFiniteRepresentation (I := I)
          (inferInstance : Module.Finite ℂ μ) μ.ρ)
        (hi : Representation.IsIrreducible μ.ρ),
        compactTypeMk μ hμ hi ∈ petiteCompactTypes A KC Z δ →
        Representation.IsIrreducible (compactMultiplicityRepresentation (μ := μ.ρ) hδ) ∧
        IsPetiteWeylRepresentation P B
          ((compactMultiplicityRepresentation (μ := μ.ρ) hδ).comp w.symm.toMonoidHom) := by
  dsimp only
  obtain ⟨w, B, hB, hquarter, hEq⟩ := exists_typeC_sphericalPetite_eq_WeylPetite_of_matrix_exponential
    hEntry b d a hdiag θ hθ hθi hneg φ hφ η hη hs
  refine ⟨w, B, hB, hquarter, hEq, ?_⟩
  intro μ hμ hi hpet
  let : Representation.IsIrreducible μ.ρ := hi
  obtain ⟨hl, f, hf⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A KC _ _ μ hμ hi).mp hpet
  have h0 (α : a.root) : η α 0 = 1 :=
    symplecticCompactMatrixExponential_zero (η α) _ (hη α)
  have hlevel := (hasCompactTypeLevelAtMost_mk _ 2 μ hμ hi).mp hl
  have hfixed : Representation.invariants
      (μ.ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ KC ≤ KC))) ≠ ⊥ := by
    intro hbot
    have hmem : f 1 ∈ Representation.invariants
        (μ.ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ KC ≤ KC))) := by
      intro m
      simpa only [LinearMap.comp_apply, Representation.trivial_apply,
        Representation.IntertwiningMap.toLinearMap_apply] using
        (LinearMap.congr_fun (f.isIntertwining' m) 1).symm
    rw [hbot, Submodule.mem_bot, ← map_zero f] at hmem
    exact one_ne_zero (hf hmem)
  have hm := typeC_prescribed_sphericalMultiplicity_irreducible_of_matrix_exponential (IC := I) (V := μ)
    hEntry b d a hdiag θ hθ hθi hneg φ hφ η hη hs h0
    (inferInstance : Module.Finite ℂ μ) μ.ρ hμ hlevel hfixed
  let τ := compactMultiplicityRepresentation (μ := μ.ρ) (trivial_comp_cartan_inclusion A KC)
  let σ := FDRep.of τ
  have hσ : Representation.IsIrreducible σ.ρ := hm
  refine ⟨hm, (hEq σ hσ).mp ?_⟩
  apply (weylTypeMk_mem_petiteWeylConstituents_iff A KC _ _ _ σ hσ).mpr
  exact ⟨μ, hμ, hi, hpet, Representation.IntertwiningMap.id τ, fun _ _ h ↦ h⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- For the prescribed positive-rank diagonal symplectic family, the same Weyl
identification gives the equality of spherical petite constituents and the
irreducibility and petiteness of each spherical petite compact multiplicity.

Blueprint: unitary_shimura.type_c_spherical_multiplicity_from_table
-/
theorem exists_typeC_sphericalPetite_eq_WeylPetite_and_individual
    [ConnectedSpace ↥KC] [IsTopologicalGroup ↥KC]
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (b : K →* G) (e : G ≃* Sp) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hde : ∀ (X : 𝔤) (t : ℝ), (e (lieGroupExp (I := IG) (t • X)) : R) =
      NormedSpace.exp (t • (d X : R)))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K) (hr : ∀ α, IsNormalizedRootRotation (IG := IG) (IK := IK) b (φ α) (γ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t, (η α t).val = e (b (γ α t)))
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (η α)) :
    let P := IsKilling.rootSystem a
    let Z (α : a.root) := rootCompactGenerator (I := I) (η α) (by
      apply Subtype.ext
      change (η α 0).val = (1 : Sp)
      rw [hη, (hr α).2.1, map_one, map_one])
    let δ := Representation.trivial ℂ ↥(A ⊓ KC) ℂ
    let hδ := trivial_comp_cartan_inclusion A KC
    ∃ (w : W ≃* P.weylGroup) (B : P.Base), TauCeti.HasCartanType P B (.C (n + 1)) ∧
      (∀ (σ : FDRep ℂ W) (hσ : Representation.IsIrreducible σ.ρ),
        weylTypeMk A KC σ hσ ∈ petiteWeylConstituents A KC Z δ hδ ↔
          IsPetiteWeylRepresentation P B (σ.ρ.comp w.symm.toMonoidHom)) ∧
      ∀ (μ : FDRep ℂ KC)
        (hμ : IsSmoothFiniteRepresentation (I := I)
          (inferInstance : Module.Finite ℂ μ) μ.ρ)
        (hi : Representation.IsIrreducible μ.ρ),
        compactTypeMk μ hμ hi ∈ petiteCompactTypes A KC Z δ →
        Representation.IsIrreducible (compactMultiplicityRepresentation (μ := μ.ρ) hδ) ∧
        IsPetiteWeylRepresentation P B
          ((compactMultiplicityRepresentation (μ := μ.ρ) hδ).comp w.symm.toMonoidHom) := by
  have he (α : a.root) (t : ℝ) : (η α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R)) := by
    rw [hη]
    exact typeCPrescribedRootRotation_matrix_exponential b (hφ α).1 e d hde (φ α) (γ α) (hr α) t
  obtain ⟨w, B, hB, _, hEq, hindividual⟩ :=
    exists_typeC_sphericalPetite_eq_WeylPetite_and_individual_of_matrix_exponential
      hEntry b d a hdiag θ hθ hθi hneg φ hφ η he hs
  exact ⟨w, B, hB, hEq, hindividual⟩

end Spherical

end Langlands.RealCoveringGroups
