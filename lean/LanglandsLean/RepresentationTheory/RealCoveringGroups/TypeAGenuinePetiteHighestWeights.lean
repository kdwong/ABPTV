import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetitePositiveRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation

/-! # Highest weights in the genuine type A tensor extensions -/

noncomputable section

open scoped ContDiff Manifold LieGroup TensorProduct
open LieAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance typeAPetiteHighestWeightRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option quotPrecheck false

/-- The paired diagonal entries and the positive root vectors specify a
highest weight for the differentiated compact representation. The order
of the positive root vectors is given by the height function `h`. -/
def HasPairedCompactHighestWeight
    {L H K J V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [TopologicalSpace H] {I : ModelWithCorners ℝ L H} [I.Boundaryless]
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [T2Space K]
    [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] {r : ℕ}
    (b : Fin r ↪ J) (opp : J → J) (ho : Function.Involutive opp) (h : J → ℝ)
    (φ : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ) (weight : Fin r → ℂ) : Prop :=
  let D := (complexifiedFiniteRepresentationLieHom hV μ hμ).comp φ.symm.toLieHom
  ∃ v : V, v ≠ 0 ∧ (∀ i, D (orthogonalPairingRootVector opp ho (b i) (b i)) v = weight i • v) ∧
    ∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) v = 0

/-- Transport of a highest weight along an equivalence of smooth
representations of the actual compact group. -/
theorem HasPairedCompactHighestWeight.of_equiv
    {L H K J V W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [TopologicalSpace H] {I : ModelWithCorners ℝ L H} [I.Boundaryless]
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [T2Space K]
    [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [AddCommGroup W] [Module ℂ W]
    [Module ℝ W] [IsScalarTower ℝ ℂ W] {r : ℕ}
    (b : Fin r ↪ J) (opp : J → J) (ho : Function.Involutive opp) (h : J → ℝ)
    (φ : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (ν : Representation ℂ K W)
    (hν : IsSmoothFiniteRepresentation (I := I) hW ν)
    (weight : Fin r → ℂ) (e : Representation.Equiv μ ν)
    (H : HasPairedCompactHighestWeight b opp ho h φ hV μ hμ weight) :
    HasPairedCompactHighestWeight b opp ho h φ hW ν hν weight := by
  let dμ := complexifiedFiniteRepresentationLieHom hV μ hμ
  let dν := complexifiedFiniteRepresentationLieHom hW ν hν
  obtain ⟨v, hv, hw, hp⟩ := H
  have intertwines (X : ℂ ⊗[ℝ] GroupLieAlgebra I K) :
      e (dμ X v) = dν X (e v) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul c X =>
      simp only [dμ, dν, complexifiedFiniteRepresentationLieHom_apply,
        complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply, map_smul]
      rw [finiteRepresentationDifferential_intertwines hV hW μ ν hμ hν e]
    | add x y hx hy => simp [hx, hy]
  refine ⟨e v, fun H ↦ hv (e.toLinearEquiv.injective (by simpa using H)), ?_, ?_⟩
  · intro i
    change dν (φ.symm (orthogonalPairingRootVector opp ho (b i) (b i))) (e v) = weight i • e v
    rw [← intertwines]
    exact (congrArg e (hw i)).trans (map_smul e _ _)
  · intro i j hij
    change dν (φ.symm (orthogonalPairingRootVector opp ho i j)) (e v) = 0
    rw [← intertwines]
    exact (congrArg e (hp i j hij)).trans (map_zero e)

variable {L H K N J F : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace H] {I : ModelWithCorners ℝ L H} [I.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [T2Space K]
  [Group N] [Fintype J] [DecidableEq J]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

variable {r k : ℕ}
local notation "E" => (twoRowDeletionKernel (ι := J) k).toSubmodule
local notation "V" => E ⊗[ℂ] F

local instance typeAPetiteHighestWeightCoefficientGroup : AddCommGroup ↥E := (E).addCommGroup

local instance typeAPetiteHighestWeightRealModule : Module ℝ V := Module.restrictScalars ℝ ℂ _
local instance typeAPetiteHighestWeightScalarTower : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ _

/-- A pseudospherical compact extension, with the prescribed joint sign
on the lifted half rotations, has the spin or half-spin highest weight. -/
theorem typeAGenuinePetite_spin_highestWeight_of_pseudospherical
    (b : Fin r ↪ J) (opp : J → J) (ho : Function.Involutive opp) (h : J → ℝ)
    (hh : ∀ j, h (opp j) = -h j) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (b i)) (hsurj : ∀ j, 0 < h j → ∃ i, b i = j)
    (hanti : StrictAnti (h ∘ b))
    (negativeLast : Bool) (heven : negativeLast = true → ∀ j, opp j ≠ j)
    (φ : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hF : Module.Finite ℂ F) (μ₀ : Representation ℂ K F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) hF μ₀)
    (γ : Fin r → ℝ → K) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (4 * Real.pi) = 1)
    (hφ : ∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ i) (h0 i)) =
      orthogonalPairingRootVector opp ho (b i) (b i))
    (hlevel₀ : ∀ i a, (imaginaryFiniteRepresentationDifferential hF μ₀ hμ₀
      (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue a → ‖a‖ ≤ 1 / 2)
    (hA : ∀ i, μ₀ (γ i Real.pi) * μ₀ (γ i Real.pi) = -1)
    (x : F) (hx : x ≠ 0)
    (hweight : ∀ i, (Complex.I • μ₀ (γ i Real.pi)) x =
      (if negativeLast = true ∧ i.val + 1 = r then (-1 : ℂ) else 1) • x) :
    let D := (complexifiedFiniteRepresentationLieHom hF μ₀ hμ₀).comp φ.symm.toLieHom
    (∀ i, D (orthogonalPairingRootVector opp ho (b i) (b i)) x =
      ((typeAGenuinePetiteDoubledWeight r 0 negativeLast i : ℂ) / 2) • x) ∧
    ∀ i l, h l < h i → D (orthogonalPairingRootVector opp ho i l) x = 0 := by
  classical
  intro D
  let B (i : Fin r) := orthogonalPairingRootVector opp ho (b i) (b i)
  let Q (i : Fin r) := D ((2 : ℂ) • B i)
  let R := {a : J × J // h a.2 < h a.1 ∧ a.1 ≠ opp a.2}
  let X (a : R) := D (orthogonalPairingRootVector opp ho a.val.1 a.val.2)
  let shift (a : R) (i : Fin r) : ℤ :=
    2 * (typeAPairedCoordinate (opp := opp) b i a.val.1 -
      typeAPairedCoordinate (opp := opp) b i a.val.2)
  have hQ (i : Fin r) : Q i = Complex.I • μ₀ (γ i Real.pi) := by
    change D ((2 : ℂ) • B i) = _
    rw [map_smul]
    have hB : D (B i) = imaginaryFiniteRepresentationDifferential hF μ₀ hμ₀
        (rootCompactGenerator (I := I) (γ i) (h0 i)) := by
      change complexifiedFiniteRepresentationLieHom hF μ₀ hμ₀ (φ.symm (B i)) = _
      rw [← show φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ i) (h0 i)) =
        B i from hφ i, φ.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
        complexifiedFiniteRepresentationDifferential_tmul]
      rfl
    rw [hB]
    exact doubled_pseudospherical_rotation hF μ₀ hμ₀ (γ i) (hγ i) (h0 i)
      (hadd i) (hperiod i) (hlevel₀ i) (hA i)
  have hQ2 (i : Fin r) : Q i * Q i = 1 := by
    rw [hQ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, hA,
      neg_one_smul, neg_neg]
  have hxQ (i : Fin r) :
      Q i x = (typeAGenuinePetiteDoubledWeight r 0 negativeLast i : ℂ) • x := by
    rw [hQ, hweight]
    cases hε : negativeLast <;> by_cases hi : i.val + 1 = r <;>
      simp [typeAGenuinePetiteDoubledWeight, hε, hi]
  have hs (a : R) : ∃ i : Fin r, (negativeLast = true → i.val + 1 < r) ∧ 0 < shift a i := by
    obtain ⟨i, hi, _, hgt⟩ := exists_first_positive_pairedRootCoordinate ho b hh hpos
      negativeLast hinj hsurj hanti heven a.val.1 a.val.2 a.property.1 a.property.2
    exact ⟨i, hi, by dsimp [shift]; omega⟩
  have hb (a : R) (i : Fin r) : ⁅Q i, X a⁆ = (shift a i : ℂ) • X a := by
    change ⁅D ((2 : ℂ) • B i), D (orthogonalPairingRootVector opp ho a.val.1 a.val.2)⁆ = _
    rw [← D.map_lie, lie_doubled_pairedDiagonal_rootVector, map_smul]
  have hkill := exists_typeAGenuinePetite_highestWeight_of_trivial negativeLast Q X hQ2 shift hs hb x hx hxQ
  constructor
  · intro i
    change D (B i) x = _
    have he := hxQ i
    change D ((2 : ℂ) • B i) x = _ at he
    rw [map_smul, LinearMap.smul_apply] at he
    have he' := congrArg (fun y : F ↦ (1 / 2 : ℂ) • y) he
    rw [smul_smul, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at he'
    simpa only [div_eq_mul_inv, one_mul, mul_comm (2 : ℂ)⁻¹] using he'
  · intro i l hil
    by_cases he : i = opp l
    · have hzero : orthogonalPairingRootVector opp ho i l = 0 := by
        apply Subtype.ext
        change Matrix.single i l (1 : ℂ) - Matrix.single (opp l) (opp i) 1 = 0
        rw [he, ho, sub_self]
      rw [hzero, map_zero, LinearMap.zero_apply]
    · exact hkill ⟨(i, l), hil, he⟩

/-- The highest weight of the nontrivial two-row normalizer tensor
extension, in the paired matrix coordinates for the compact Lie algebra.
The hypotheses give the actual rotation family and the sign eigenvector
of the pseudospherical factor. -/
theorem typeAGenuinePetite_highestWeight_of_normalizerTensor_extension
    (hk : k + 1 ≤ r) (p : Fin r × Bool ↪ J) (b : Fin r ↪ J)
    (opp : J → J) (ho : Function.Involutive opp) (h : J → ℝ)
    (hh : ∀ j, h (opp j) = -h j) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (b i)) (hsurj : ∀ j, 0 < h j → ∃ i, b i = j)
    (hanti : StrictAnti (h ∘ b))
    (negativeLast : Bool) (heven : negativeLast = true → ∀ j, opp j ≠ j)
    (φ : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (M : Subgroup N) [M.Normal] (j : N →* K)
    (w : N ⧸ M ≃* Equiv.Perm J)
    (hF : Module.Finite ℂ F) (μ₀ : Representation ℂ K F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) hF μ₀)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hres : μ.comp j = normalizerTensorRepresentation M (μ₀.comp j)
      ((twoRowDeletionKernel (ι := J) k).toRepresentation.comp w.toMonoidHom))
    (γ : Fin r → ℝ → K) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (4 * Real.pi) = 1)
    (hφ : ∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := I) (γ i) (h0 i)) =
      orthogonalPairingRootVector opp ho (b i) (b i))
    (hlevel₀ : ∀ i a, (imaginaryFiniteRepresentationDifferential hF μ₀ hμ₀
      (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue a → ‖a‖ ≤ 1 / 2)
    (hlevel : ∀ i a, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue a → ‖a‖ ≤ 2)
    (hg : ∀ i, μ (γ i (2 * Real.pi)) = -1)
    (hA : ∀ i, μ₀ (γ i Real.pi) * μ₀ (γ i Real.pi) = -1)
    (q : Fin r → N) (hq : ∀ i, j (q i) = γ i (Real.pi / 2))
    (hw : ∀ i, w (q i : N ⧸ M) = typeAPlaneSwap p i)
    (x : F) (hx : x ≠ 0)
    (hweight : ∀ i, (Complex.I • μ₀ (γ i Real.pi)) x =
      (if (i.val < k + 1) ≠ (negativeLast = true ∧ i.val + 1 = r) then (-1 : ℂ) else 1) • x) :
    let D := (complexifiedFiniteRepresentationLieHom hV μ hμ).comp φ.symm.toLieHom
    ∃ v : V, v ≠ 0 ∧
      (∀ i, D (orthogonalPairingRootVector opp ho (b i) (b i)) v =
        ((typeAGenuinePetiteDoubledWeight r (k + 1) negativeLast i : ℂ) / 2) • v) ∧
      ∀ i l, h l < h i → D (orthogonalPairingRootVector opp ho i l) v = 0 := by
  classical
  intro D
  let B (i : Fin r) := orthogonalPairingRootVector opp ho (b i) (b i)
  let Z (i : Fin r) := rootCompactGenerator (I := I) (γ i) (h0 i)
  let Q (i : Fin r) := (2 : ℂ) • imaginaryFiniteRepresentationDifferential hV μ hμ (Z i)
  let A (i : Fin r) : Module.End ℂ F := Complex.I • μ₀ (γ i Real.pi)
  let R := {a : J × J // h a.2 < h a.1 ∧ a.1 ≠ opp a.2}
  let X (a : R) := D (orthogonalPairingRootVector opp ho a.val.1 a.val.2)
  let shift (a : R) (i : Fin r) : ℤ :=
    2 * (typeAPairedCoordinate (opp := opp) b i a.val.1 -
      typeAPairedCoordinate (opp := opp) b i a.val.2)
  have hB (i : Fin r) : D (B i) = imaginaryFiniteRepresentationDifferential hV μ hμ (Z i) := by
    change complexifiedFiniteRepresentationLieHom hV μ hμ (φ.symm (B i)) = _
    rw [← show φ (Complex.I ⊗ₜ[ℝ] Z i) = B i from hφ i, φ.symm_apply_apply,
      complexifiedFiniteRepresentationLieHom_apply, complexifiedFiniteRepresentationDifferential_tmul]
    rfl
  have hA' (i : Fin r) : A i * A i = 1 := by
    dsimp [A]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I, hA,
      neg_one_smul, neg_neg]
  let e := TensorProduct.comm ℂ E F
  have hQ (i : Fin r) (v : V) :
      e (Q i v) = TensorProduct.map (A i)
        ((2 : ℂ) • (twoRowDeletionKernel (ι := J) k).toRepresentation (typeAPlaneSwap p i) - 1)
        (e v) := by
    have hs : (q i : N ⧸ M) ^ 2 = 1 := by
      apply w.injective
      rw [map_pow, map_one, hw, pow_two]
      exact Equiv.swap_mul_self _ _
    have ht := doubled_petite_normalizerTensor_rotation M j _ hF μ₀ hμ₀ hV μ hμ hres
      (γ i) (hγ i) (h0 i) (hadd i) (hperiod i) (hlevel₀ i) (hlevel i) (hg i) (hA i)
      (q i) (hq i) hs v
    simpa only [e, Q, Z, A, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hw] using ht
  have hlevels (m : Fin r → ℤ) (v : V) (hv : v ≠ 0) (hm : ∀ i, Q i v = (m i : ℂ) • v)
      (i : Fin r) : |m i| = 1 ∨ |m i| = 3 :=
    abs_doubled_weight_of_genuine_petite_rotation hV μ hμ (γ i) (hγ i) (h0 i) (hadd i)
      (hg i) (hlevel i) (m i) v hv (hm i)
  have hs (a : R) : ∃ j : Fin r, (negativeLast = true → j.val + 1 < r) ∧
      (∀ i : Fin r, i < j → shift a i = 0) ∧ 0 < shift a j := by
    obtain ⟨i, hi, hprev, hgt⟩ := exists_first_positive_pairedRootCoordinate ho b hh hpos
      negativeLast hinj hsurj hanti heven a.val.1 a.val.2 a.property.1 a.property.2
    exact ⟨i, hi, fun l hl ↦ by simp [shift, hprev l hl], by dsimp [shift]; omega⟩
  have hb (a : R) (i : Fin r) : ⁅Q i, X a⁆ = (shift a i : ℂ) • X a := by
    have hQ' : Q i = D ((2 : ℂ) • B i) := by rw [map_smul, hB]
    rw [hQ']
    change ⁅D ((2 : ℂ) • B i), D (orthogonalPairingRootVector opp ho a.val.1 a.val.2)⁆ = _
    rw [← D.map_lie, lie_doubled_pairedDiagonal_rootVector, map_smul]
  obtain ⟨v, hv, hvQ, hvX⟩ := exists_typeAGenuinePetite_highestWeight_of_tensor p hk negativeLast
    A hA' Q X e hQ hlevels shift hs hb x hx hweight
  refine ⟨v, hv, fun i ↦ ?_, fun i l hil ↦ ?_⟩
  · change D (B i) v = _
    have he := hvQ i
    change ((2 : ℂ) • imaginaryFiniteRepresentationDifferential hV μ hμ (Z i)) v = _ at he
    rw [← hB, LinearMap.smul_apply] at he
    have he' := congrArg (fun y : V ↦ (1 / 2 : ℂ) • y) he
    rw [smul_smul, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at he'
    simpa only [div_eq_mul_inv, one_mul, mul_comm (2 : ℂ)⁻¹] using he'
  · by_cases he : i = opp l
    · have hzero : orthogonalPairingRootVector opp ho i l = 0 := by
        apply Subtype.ext
        change Matrix.single i l (1 : ℂ) - Matrix.single (opp l) (opp i) 1 = 0
        rw [he, ho, sub_self]
      rw [hzero, map_zero, LinearMap.zero_apply]
    · exact hvX ⟨(i, l), hil, he⟩

end Langlands.RealCoveringGroups
