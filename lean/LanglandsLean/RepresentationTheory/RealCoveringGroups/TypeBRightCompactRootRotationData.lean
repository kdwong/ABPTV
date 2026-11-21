import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCoveredPlaneDoubleBracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCoveredHalfTurnAnticommutation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteRootIndex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteWeylClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSimplyLacedRankTwo
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths

/-!
# Root-indexed rotations on the actual right compact double cover

For an ordered coordinate pair $(i,j)$, the associated compact tangent is the
elementary skew matrix $E_{ij}-E_{ji}$. Two such pairs have exactly one common
coordinate precisely when one of the four conditions in
`typeBPlanePairHasOneCommonCoordinate` holds. Reversing an ordered pair changes
its lifted half-turn by the nonidentity element of the covering kernel.

The diagonal split Cartan is used only to index these rotations and their
reflections. The compact covering group is the given double cover of the
orthogonal group. No extension of this covering group to a special linear
group is assumed.
-/

noncomputable section

open CliffordAlgebra LieAlgebra LieModule Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

/-- Two ordered pairs of distinct coordinates have exactly one common
coordinate when precisely one endpoint is shared, with the other endpoints
distinct. The four alternatives retain both possible orientations. -/
def typeBPlanePairHasOneCommonCoordinate {J : Type*} (i j k l : J) : Prop :=
  (j = k ∧ i ≠ l) ∨ (i = l ∧ j ≠ k) ∨
    (i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k)

private theorem oneCommonCoordinate_of_odd_kronecker_pairing
    {J : Type*} [DecidableEq J] (i j k l : J) (hij : i ≠ j)
    (hodd : ¬ Even ((if i = k then 1 else 0 : ℤ) - (if j = k then 1 else 0) -
      (if i = l then 1 else 0) + (if j = l then 1 else 0))) :
    typeBPlanePairHasOneCommonCoordinate i j k l := by
  by_cases hik : i = k
  · by_cases hjl : j = l
    · subst k
      subst l
      simp [hij, hij.symm] at hodd
    · exact Or.inr (Or.inr (Or.inl ⟨hik, hjl⟩))
  · by_cases hil : i = l
    · by_cases hjk : j = k
      · subst l
        subst k
        simp [hij, hij.symm] at hodd
      · exact Or.inr (Or.inl ⟨hil, hjk⟩)
    · by_cases hjk : j = k
      · exact Or.inl ⟨hjk, hil⟩
      · by_cases hjl : j = l
        · exact Or.inr (Or.inr (Or.inr ⟨hjl, hik⟩))
        · simp [hik, hil, hjk, hjl] at hodd

private theorem elementarySkewMatrix_doubleBracket_oneCommonCoordinate
    {J : Type*} [Fintype J] [DecidableEq J] (i j k l : J)
    (hij : i ≠ j) (hkl : k ≠ l)
    (h : typeBPlanePairHasOneCommonCoordinate i j k l) :
    ⁅(Matrix.single i j 1 - Matrix.single j i 1 : Matrix J J ℝ),
      ⁅(Matrix.single i j 1 - Matrix.single j i 1 : Matrix J J ℝ),
        (Matrix.single k l 1 - Matrix.single l k 1 : Matrix J J ℝ)⁆⁆ =
      -(Matrix.single k l 1 - Matrix.single l k 1 : Matrix J J ℝ) := by
  rcases h with ⟨hjk, hil⟩ | ⟨hil, hjk⟩ | ⟨hik, hjl⟩ | ⟨hjl, hik⟩
  · subst k
    simp [Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, hij, hij.symm, hkl, hkl.symm,
      hil, hil.symm] <;> abel
  · subst l
    simp [Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, hij, hij.symm, hkl, hkl.symm,
      hjk, hjk.symm] <;> abel
  · subst k
    simp [Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, hij, hij.symm, hkl, hkl.symm,
      hjl, hjl.symm] <;> abel
  · subst l
    simp [Ring.lie_def, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, hij, hij.symm, hkl, hkl.symm,
      hik, hik.symm] <;> abel

variable {n : ℕ} {R : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Cl" => CliffordAlgebra Q₋
local notation "v" => fun i : J ↦ CliffordAlgebra.ι Q₋ (Pi.basisFun ℝ J i)

local instance rightRootRotationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- Reversing an oriented coordinate plane exchanges its first two entries
and retains all remaining entries. -/
def typeBReversePlane (e : U) : U :=
  (Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1)
    (Equiv.refl (Fin (Fintype.card J - 2)))).trans e

@[simp] theorem typeBReversePlane_zero (e : U) :
    typeBReversePlane e (.inl 0) = e (.inl 1) := by
  simp [typeBReversePlane]

@[simp] theorem typeBReversePlane_one (e : U) :
    typeBReversePlane e (.inl 1) = e (.inl 0) := by
  simp [typeBReversePlane]

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The actual compact tangents satisfy the double-bracket relation for
all four orientations of two planes with one common coordinate. -/
theorem typeBRightCompactPlane_doubleBracket_oneCommonCoordinate
    (e f : U)
    (h : typeBPlanePairHasOneCommonCoordinate
      (e (.inl 0)) (e (.inl 1)) (f (.inl 0)) (f (.inl 1))) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    let Z (g : U) := rootCompactGenerator (I := Iₒ)
      (typeACoveredCompactPlaneRotation C hp g) (typeACoveredCompactPlaneRotation_zero C hp g)
    ⁅Z e, ⁅Z e, Z f⁆⁆ = -Z f := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro Z
  obtain ⟨d, hd⟩ := exists_typeBCoveredCompact_realLieEquiv_with_planes C hp
  have hij : e (.inl 0) ≠ e (.inl 1) := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj (e.injective h))
  have hkl : f (.inl 0) ≠ f (.inl 1) := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj (f.injective h))
  apply d.injective
  change d ⁅Z e, ⁅Z e, Z f⁆⁆ = d (-Z f)
  rw [d.map_lie, d.map_lie, map_neg]
  apply Subtype.ext
  change ⁅(d (Z e) : Matrix J J ℝ), ⁅(d (Z e) : Matrix J J ℝ),
    (d (Z f) : Matrix J J ℝ)⁆⁆ = -(d (Z f) : Matrix J J ℝ)
  rw [hd, hd]
  exact elementarySkewMatrix_doubleBracket_oneCommonCoordinate
    (e (.inl 0)) (e (.inl 1)) (f (.inl 0)) (f (.inl 1)) hij hkl h

section CliffordHalfTurns

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E r) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hz hx in
set_option backward.isDefEq.respectTransparency false in
/-- Reversal of the oriented plane multiplies its actual lifted half-turn
by the nonidentity element of the covering kernel. -/
theorem typeBRightCompactPlane_reverse_pi (e : U) :
    typeACoveredCompactPlaneRotation C hp (typeBReversePlane e) Real.pi =
      C.z * typeACoveredCompactPlaneRotation C hp e Real.pi := by
  have hij : e (.inl 0) ≠ e (.inl 1) := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj (e.injective h))
  have hanti : v (e (.inl 1)) * v (e (.inl 0)) =
      -(v (e (.inl 0)) * v (e (.inl 1))) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
      (typeDCliffordCoordinate_ortho (-1) _ _ hij.symm)
  apply E.injective
  rw [map_mul]
  apply Subtype.ext
  change (E (typeACoveredCompactPlaneRotation C hp (typeBReversePlane e) Real.pi) : Cl) =
    (E C.z : Cl) * (E (typeACoveredCompactPlaneRotation C hp e Real.pi) : Cl)
  rw [typeBCoveredCompactPlaneRotation_pi_clifford C hp E hx,
    typeBCoveredCompactPlaneRotation_pi_clifford C hp E hx, hz]
  simpa only [typeBReversePlane_zero, typeBReversePlane_one, neg_one_mul, neg_neg]
    using congrArg (fun x : Cl ↦ -x) hanti

include hz hx in
/-- In a genuine representation, reversal of a lifted plane half-turn
negates its operator. -/
theorem genuine_typeBRightCompactPlane_reverse_pi
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ R W) (hg : C.IsGenuine ρ) (e : U) :
    ρ (typeACoveredCompactPlaneRotation C hp (typeBReversePlane e) Real.pi) =
      -ρ (typeACoveredCompactPlaneRotation C hp e Real.pi) := by
  have hscalar : ρ C.z = -1 := LinearMap.ext hg
  rw [typeBRightCompactPlane_reverse_pi C hp E hz hx, map_mul, hscalar, neg_one_mul]

include hz hx in
/-- Half-turn operators anticommute for every orientation of two planes
having exactly one common coordinate. -/
theorem genuine_typeBRightCompactPlane_pi_anticommute_oneCommonCoordinate
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ R W) (hg : C.IsGenuine ρ) (e f : U)
    (h : typeBPlanePairHasOneCommonCoordinate
      (e (.inl 0)) (e (.inl 1)) (f (.inl 0)) (f (.inl 1))) :
    ρ (typeACoveredCompactPlaneRotation C hp e Real.pi) *
        ρ (typeACoveredCompactPlaneRotation C hp f Real.pi) =
      -(ρ (typeACoveredCompactPlaneRotation C hp f Real.pi) *
        ρ (typeACoveredCompactPlaneRotation C hp e Real.pi)) := by
  rcases h with ⟨hjk, hil⟩ | ⟨hil, hjk⟩ | ⟨hik, hjl⟩ | ⟨hjl, hik⟩
  · exact genuine_typeBCoveredCompactPlaneRotation_pi_anticommute
      C hp E hz hx ρ hg e f hjk hil
  · have hanti := genuine_typeBCoveredCompactPlaneRotation_pi_anticommute
      C hp E hz hx ρ hg f e hil.symm hjk.symm
    simpa only [neg_neg] using (congrArg (fun x : Module.End ℂ W ↦ -x) hanti).symm
  · have hanti := genuine_typeBCoveredCompactPlaneRotation_pi_anticommute
      C hp E hz hx ρ hg (typeBReversePlane e) f (by simpa using hik)
      (by simpa using hjl)
    rw [genuine_typeBRightCompactPlane_reverse_pi C hp E hz hx ρ hg] at hanti
    simpa only [neg_mul, mul_neg, neg_neg]
      using congrArg (fun x : Module.End ℂ W ↦ -x) hanti
  · have hanti := genuine_typeBCoveredCompactPlaneRotation_pi_anticommute
      C hp E hz hx ρ hg e (typeBReversePlane f) (by simpa using hjl)
      (by simpa using hik)
    rw [genuine_typeBRightCompactPlane_reverse_pi C hp E hz hx ρ hg] at hanti
    simpa only [neg_mul, mul_neg, neg_neg]
      using congrArg (fun x : Module.End ℂ W ↦ -x) hanti

end CliffordHalfTurns

section RootCoordinates

variable {V : Type*} [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V]
  [IsKilling ℝ V]
  (D : V ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℝ)

local notation "a" => typeADiagonalCartanIn D
local notation "P" => IsKilling.rootSystem a

private local instance : (typeADiagonalCartanIn D).IsCartanSubalgebra :=
  typeADiagonalCartanIn_isCartan D

private local instance : IsTriangularizable ℝ (typeADiagonalCartanIn D) V := by
  letI : IsKilling ℝ (LieAlgebra.SpecialLinear.sl J ℝ) := isKilling_typeASpecialLinear
  letI : (typeADiagonalLieCartan («J» := J)).IsCartanSubalgebra := typeADiagonalLieCartan_isCartan
  letI : IsTriangularizable ℝ (typeADiagonalLieCartan («J» := J))
      (LieAlgebra.SpecialLinear.sl J ℝ) := isTriangularizable_typeADiagonalLieCartan
  exact isTriangularizable_comap_lieEquiv D typeADiagonalLieCartan

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- In coordinate-root notation, the Cartan integer is the sum of the
four Kronecker terms obtained by evaluating the second root on the first
coroot. -/
theorem typeBRightRootPlane_pairingIn
    (e : (a).root → U)
    (he : ∀ (α : (a).root) (X : a), α.1 X =
      (D X.val : Matrix J J ℝ) (e α (.inl 0)) (e α (.inl 0)) -
        (D X.val : Matrix J J ℝ) (e α (.inl 1)) (e α (.inl 1)))
    (α β : (a).root) :
    (P).pairingIn ℤ β α =
      (if e α (.inl 0) = e β (.inl 0) then 1 else 0 : ℤ) -
        (if e α (.inl 1) = e β (.inl 0) then 1 else 0) -
        (if e α (.inl 0) = e β (.inl 1) then 1 else 0) +
        (if e α (.inl 1) = e β (.inl 1) then 1 else 0) := by
  classical
  have hne : e α (.inl 0) ≠ e α (.inl 1) := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj ((e α).injective h))
  have hc := typeADiagonalCartanIn_coroot_matrix D a (fun _ ↦ Iff.rfl)
    α (e α (.inl 0)) (e α (.inl 1)) hne (he α)
  apply (Int.cast_injective (α := ℝ))
  change algebraMap ℤ ℝ ((P).pairingIn ℤ β α) = _
  rw [(P).algebraMap_pairingIn ℤ, IsKilling.rootSystem_pairing_apply, he β, hc]
  simp only [Matrix.diagonal_apply_eq, Pi.sub_apply, Pi.single_apply,
    Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
  simp only [eq_comm]
  ring

/-- For a type $A$ diagonal root system of positive rank, adjacent roots
give coordinate planes with exactly one common coordinate. -/
theorem typeBRightRootPlanes_share_one_coordinate
    (hn : 1 ≤ n) (e : (a).root → U)
    (he : ∀ (α : (a).root) (X : a), α.1 X =
      (D X.val : Matrix J J ℝ) (e α (.inl 0)) (e α (.inl 0)) -
        (D X.val : Matrix J J ℝ) (e α (.inl 1)) (e α (.inl 1)))
    (b : (P).Base) (s : b.support ≃ Fin n)
    (hCartan : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j))
    (α β : (a).root) (hAdj : AreAdjacentRoots P α β) :
    typeBPlanePairHasOneCommonCoordinate
      (e α (.inl 0)) (e α (.inl 1)) (e β (.inl 0)) (e β (.inl 1)) := by
  classical
  letI : (P).IsIrreducible := typeA_rootSystem_isIrreducible b s hCartan hn
  letI : Nonempty (a).root := ⟨α⟩
  have hType : TauCeti.HasCartanType P b (.A n) := ⟨s, hCartan⟩
  let form := (P).posRootForm ℤ
  have hlen (γ δ : (a).root) : form.rootLength γ = form.rootLength δ :=
    Langlands.RootData.rootLength_eq_of_hasCartanType_isSimplyLaced
      P b hType (by trivial) form γ δ
  have hlenB (γ δ : (a).root) :
      form.form ((P).root γ) ((P).root γ) = form.form ((P).root δ) ((P).root δ) := by
    rw [← form.algebraMap_rootLength, ← form.algebraMap_rootLength, hlen γ δ]
  have hodd :=
    (not_even_pairingIn_iff_areAdjacentRoots P form.toInvariantForm hlenB α β).mpr hAdj
  rw [typeBRightRootPlane_pairingIn D e he α β] at hodd
  exact oneCommonCoordinate_of_odd_kronecker_pairing _ _ _ _
    (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj ((e α).injective h))) hodd

section RootRotationData

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E r) : Module.End ℝ (Fin (n + 1) → ℝ)))

local notation "Nᵣ" => typeBRightCompactNormalizer C
local notation "Dᵣ" => (typeBRightCompactNormalizerPermutation C).ker

include hz hx in
set_option backward.isDefEq.respectTransparency false in
/-- The actual right compact cover admits a root-indexed family of lifted
plane rotations with the diagonal type $A$ roots, all coordinate pairs,
the actual finite normalizer quotient, the genuine period, and both
rank-two relations for every pair of adjacent roots. -/
theorem exists_typeBRightCompactRoot_rotation_data
    (hn : 1 ≤ n) {F : Type*} [AddCommGroup F] [Module ℂ F]
    (μ₀ : Representation ℂ R F) (hg₀ : C.IsGenuine μ₀) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∃ (e : (a).root → U) (b : (P).Base) (s : b.support ≃ Fin n)
      (u : Equiv.Perm J ≃* (P).weylGroup) (q : (a).root → Nᵣ),
      (∀ (α : (a).root) (X : a), α.1 X =
        (D X.val : Matrix J J ℝ) (e α (.inl 0)) (e α (.inl 0)) -
          (D X.val : Matrix J J ℝ) (e α (.inl 1)) (e α (.inl 1))) ∧
      (∀ i j : J, i ≠ j → ∃ α, e α (.inl 0) = i ∧ e α (.inl 1) = j) ∧
      (∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j)) ∧
      (∀ i : b.support, u (Equiv.swap (s i).castSucc (s i).succ) =
        weylGroup.ofIdx P i.val) ∧
      (∀ α, u (Equiv.swap (e α (.inl 0)) (e α (.inl 1))) = weylGroup.ofIdx P α) ∧
      (∀ α, (q α).val = typeACoveredCompactPlaneRotation C hp (e α) (Real.pi / 2)) ∧
      (∀ α, ((typeBRightCompactWeylEquiv C).trans u)
        (QuotientGroup.mk (q α)) = weylGroup.ofIdx P α) ∧
      (∀ α, ContMDiff 𝓘(ℝ, ℝ) Iₒ ∞ (typeACoveredCompactPlaneRotation C hp (e α))) ∧
      (∀ α, typeACoveredCompactPlaneRotation C hp (e α) 0 = 1) ∧
      (∀ α t t', typeACoveredCompactPlaneRotation C hp (e α) (t + t') =
        typeACoveredCompactPlaneRotation C hp (e α) t *
          typeACoveredCompactPlaneRotation C hp (e α) t') ∧
      (∀ α, typeACoveredCompactPlaneRotation C hp (e α) (4 * Real.pi) = 1) ∧
      (∀ α, typeACoveredCompactPlaneRotation C hp (e α) (2 * Real.pi) = C.z) ∧
      (∀ α β, AreAdjacentRoots P α β →
        μ₀ (typeACoveredCompactPlaneRotation C hp (e α) Real.pi) *
            μ₀ (typeACoveredCompactPlaneRotation C hp (e β) Real.pi) =
          -(μ₀ (typeACoveredCompactPlaneRotation C hp (e β) Real.pi) *
            μ₀ (typeACoveredCompactPlaneRotation C hp (e α) Real.pi))) ∧
      (∀ α β, AreAdjacentRoots P α β →
        let Z (γ : (a).root) := rootCompactGenerator (I := Iₒ)
          (typeACoveredCompactPlaneRotation C hp (e γ))
          (typeACoveredCompactPlaneRotation_zero C hp (e γ))
        ⁅Z α, ⁅Z α, Z β⁆⁆ = -Z β) := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨e, b, s, u, he, hsurj, hCartan, hU, hW⟩ := exists_typeA_root_plane_weyl_data D
  choose q hq hperm using fun α ↦ typeBRightCompactQuarter_rotation_data C hp (e α)
  refine ⟨e, b, s, u, q, he, hsurj, hCartan, hU, hW, hq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    change u (typeBRightCompactWeylEquiv C (QuotientGroup.mk (q α))) = _
    rw [typeBRightCompactWeylEquiv_mk, hperm α, hW α]
  · exact fun α ↦ contMDiff_typeACoveredCompactPlaneRotation C hp (e α)
  · exact fun α ↦ typeACoveredCompactPlaneRotation_zero C hp (e α)
  · exact fun α t t' ↦ typeACoveredCompactPlaneRotation_add C hp (e α) t t'
  · exact fun α ↦ typeACoveredCompactPlaneRotation_four_pi C hp (e α)
  · exact fun α ↦ typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx (e α)
  · intro α β hAdj
    exact genuine_typeBRightCompactPlane_pi_anticommute_oneCommonCoordinate
      C hp E hz hx μ₀ hg₀ (e α) (e β)
      (typeBRightRootPlanes_share_one_coordinate D hn e he b s hCartan α β hAdj)
  · intro α β hAdj
    exact typeBRightCompactPlane_doubleBracket_oneCommonCoordinate C hp (e α) (e β)
      (typeBRightRootPlanes_share_one_coordinate D hn e he b s hCartan α β hAdj)

end RootRotationData
end RootCoordinates

end Langlands.RealCoveringGroups
