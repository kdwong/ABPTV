import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMixedExteriorHighestWeight

/-! # The linear symplectic compact table and highest-weight exhaustion

Home nodes: `unitary_shimura.type_c_symplectic_petite_table` and
`unitary_shimura.type_c_spherical_highest_weight_exhaustion`.
-/

noncomputable section

open Matrix Module Set Representation
open scoped BigOperators TensorProduct Manifold ContDiff MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option quotPrecheck false

attribute [local instance] complexModuleReal complexModuleScalarTower
attribute [local instance] LieRing.ofAssociativeRing


attribute [local instance] symplecticExteriorTensorModule symplecticExteriorTensorAddCommGroup

section CompactTypes

variable {n : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

local notation "J" => Fin n
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "A" => symplecticDiagonalMatrixSubgroup (Fin n)
local notation "K" => symplecticOrthogonalSubgroup (Fin n)
local notation "M" => (A ⊓ K)
local notation "N" => (show Subgroup Sp from K ⊓ Subgroup.normalizer (A : Set Sp))
local notation "W" => (↥N ⧸ (A).subgroupOf N)
local notation "L" => Matrix J J ℂ
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "Z" => (fun i : J ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))
local notation "δ" => Representation.trivial ℂ ↥M ℂ
local notation "F[" r "]" => compactMultiplicityRepresentation (μ := r)
  (trivial_comp_cartan_inclusion A K)

variable [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]

local notation "𝔨" => GroupLieAlgebra I K
local notation "matrixDifferential" => typeCMatrixDifferential

section Realization

variable [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin n))]

private theorem exists_petite_of_highestWeight_and_sphericalMultiplicity
    {V X Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    {η : Type*} (R : η → 𝔨)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (ρ : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlevel : HasRepresentationLevelAtMost hV ρ hρ R 2)
    (ν : Representation ℂ K Y) (i : IntertwiningMap ν ρ)
    (t : Representation ℂ W X) (ht : Representation.IsIrreducible t) (f : (F[ν]).Equiv t)
    (m : J → ℤ) (x : Y) (hx : i x ≠ 0)
    (hD : ∀ a, matrixDifferential e hV ρ hρ (Matrix.single a a 1) (i x) = (m a : ℂ) • i x)
    (hU : ∀ a b, a < b → matrixDifferential e hV ρ hρ (Matrix.single a b 1) (i x) = 0)
    (lower upper : ℤ)
    (hphase : ∀ i z, (matrixDifferential e hV ρ hρ (Matrix.single i i 1)).HasEigenvalue z →
      ∃ a : ℤ, lower ≤ a ∧ a ≤ upper ∧ z = (a : ℂ))
    (hfixed : ∀ (τ : FDRep ℂ K)
      (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (p : IntertwiningMap ρ τ.ρ), p (i x) ≠ 0 → ∃ u : τ, u ≠ 0 ∧
        u ∈ Representation.invariants
          (τ.ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ K)))) :
    IsSymplecticPhaseBoundedPetiteTableEntry e R m t lower upper := by
  classical
  let v : V := i x
  letI := hV
  let : IsTopologicalGroup ↥K := topologicalGroup_of_lieGroup (I := I) (n := ∞)
  let : IsSemisimpleRepresentation ρ := isSemisimpleRepresentation_of_smoothFinite hV ρ hρ
  let : Representation.IsIrreducible t := ht
  let : Representation.IsIrreducible (F[ν]) := irreducible_of_representationEquiv f
  obtain ⟨τ, hP, j, p, hp, hpv⟩ := exists_irreducible_fdRep_split_intertwiner ρ v hx
  have hj : Function.Injective j := (show Function.LeftInverse p j from hp).injective
  let hτ : Module.Finite ℂ τ := inferInstance
  let hsτ := isSmoothFiniteRepresentation_of_injective_intertwining hV hτ ρ τ.ρ hρ
    j.toLinearMap hj (j.isIntertwining τ.ρ ρ)
  have hlev := hlevel.of_injective_intertwining j hj (hW := hτ) (hτ := hsτ)
  let d := matrixDifferential e hV ρ hρ
  let dτ := matrixDifferential e hτ τ.ρ hsτ
  have hnat (X : L) (x : V) : p (d X x) = dτ X (p x) :=
    complexifiedFiniteRepresentationDifferential_natural_of_intertwining hτ hV τ.ρ ρ
      hsτ hρ p.toLinearMap (p.isIntertwining ρ τ.ρ) (e.symm X) x
  obtain ⟨u, hu, huM⟩ := hfixed τ hsτ p hpv
  letI : Finite ↥M := finite_typeCCompactCartanIntersection
  letI : Fintype ↥M := Fintype.ofFinite _
  letI : Nontrivial (CompactMultiplicity A K δ τ.ρ) :=
    nontrivial_trivial_intertwiningMap_of_fixed
      (τ.ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ K))) u hu huM
  letI : Representation.IsIrreducible τ.ρ := hP
  have hsurj : Function.Surjective (p.comp i) :=
    (IsIrreducible.surjective_or_eq_zero _).resolve_right fun H ↦ hpv (by
      have h := DFunLike.congr_fun H x
      change p (i x) = 0 at h
      exact h)
  obtain ⟨s⟩ := exists_sphericalMultiplicity_equiv_of_surjective_intertwiner A K (p.comp i) hsurj
  let g : (F[τ.ρ]).Equiv t := s.symm.trans f
  obtain ⟨a, ha⟩ := exists_ne (0 : CompactMultiplicity A K δ τ.ρ)
  obtain ⟨l, hl⟩ := exists_trivial_intertwiner_of_invariant_functional ↥M _ a ha
  refine ⟨τ, hsτ, hP, ⟨p v, hpv, ?_, ?_⟩, ?_, ⟨g⟩, ?_⟩
  · intro i
    change dτ (Matrix.single i i 1) (p v) = (m i : ℂ) • p v
    rw [← hnat, hD, map_smul]
  · intro i j hij
    change dτ (Matrix.single i j 1) (p v) = 0
    rw [← hnat, hU i j hij, map_zero]
  · exact (compactTypeMk_mem_petiteCompactTypes_iff A K R δ τ hsτ hP).mpr
      ⟨(hasCompactTypeLevelAtMost_mk R 2 τ hsτ hP).mpr hlev, l, hl⟩
  · intro i z hz
    apply hphase i z
    exact hasEigenvalue_of_injective_intertwining _ _ j.toLinearMap hj
      (fun x ↦ complexifiedFiniteRepresentationDifferential_natural_of_intertwining
        hV hτ ρ τ.ρ hρ hsτ j.toLinearMap (j.isIntertwining τ.ρ ρ)
          (e.symm (Matrix.single i i 1)) x) hz

local notation "C" => symplecticOrthogonalComplexMatrix (ι := J)
local notation "C̄" => typeCConjugateComplexMatrix (ι := J)
local notation "V[" k "]" => (⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] (⋀[ℂ]^k (J → ℂ))
local notation "b[" k "]" => Basis.tensorProduct
  ((Pi.basisFun ℂ J).exteriorPower k) ((Pi.basisFun ℂ J).exteriorPower k)
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp
  (typeCCompactWeylEquiv (ι := J)).toMonoidHom
local notation "D" => (A).subgroupOf N
local notation "iN" => Subgroup.inclusion (show N ≤ K from inf_le_left)

private def squareMatrix (positive : Bool) : K →* L := if positive then C̄ else C

private abbrev squareRepresentation (positive : Bool) (k : ℕ) :=
  matrixExteriorTensorRepresentation (squareMatrix (n := n) positive) k

private theorem squareDiagonalFixed_iff (positive : Bool) (k : ℕ) (x : V[k]) :
    (∀ g : K, g.val.val.IsDiag → squareRepresentation positive k g x = x) ↔
      x ∈ exteriorTensorDiagonalSubspace (ι := J) k := by
  have hdiag (g : K) (hg : g.val.val.IsDiag) : squareMatrix positive g = C g := by
    cases positive
    · rfl
    · exact typeCConjugateComplexMatrix_eq_of_isDiag g hg
  rw [← symplecticCompactExteriorTensor_fixed_diagonal_iff]
  apply forall_congr'; intro g; apply imp_congr_right; intro hg
  change TensorProduct.map (exteriorPower.map k (squareMatrix positive g).toLin')
    (exteriorPower.map k (squareMatrix positive g).toLin') x = x ↔
      TensorProduct.map (exteriorPower.map k (C g).toLin')
        (exteriorPower.map k (C g).toLin') x = x
  rw [hdiag g hg]

private def squareFixedEquiv (positive : Bool) (k : ℕ) : ((compactNormalizerTypeRestriction A K
      (squareRepresentation (n := n) positive k)).quotientToInvariants D).Equiv T[k] := by
  refine typeCCompactSquareTensorFixedEquiv (squareMatrix positive) k
    (squareDiagonalFixed_iff positive k) fun g ↦ ?_
  let s := typeCCompactNormalizerSignedPermutation g
  obtain ⟨d, hd, hC⟩ := typeCCompactNormalizerSignedPermutation_entries g
  let d' (i : J) : ℂ := if positive then star (d i) else d i
  refine ⟨d', fun i ↦ ?_, fun i j ↦ ?_⟩
  · change d' i * d' i = ((s.left (s.right i) : ℤ) : ℂ)
    cases positive
    · exact hd i
    · simpa [d', map_mul] using congrArg (starRingEnd ℂ) (hd i)
  · change squareMatrix positive (iN g) i j = if i = s.right j then d' j else 0
    cases positive
    · exact hC i j
    · change star (C (iN g) i j) = _
      have h : C (iN g) i j = if i = s.right j then d j else 0 := hC i j
      rw [h]
      by_cases hij : i = s.right j <;> simp [hij, d']

/-- The initial $k$ coordinates, or their images under reversal. -/
private def endCoordinates (positive : Bool) {k : ℕ} (hk : k ≤ n) : powersetCard J k :=
  let e := Fin.castLEEmb hk
  ⟨Finset.univ.map (if positive then e else e.trans Fin.revPerm.toEmbedding), by simp⟩

private theorem mem_endCoordinates (positive : Bool) {k : ℕ} (hk : k ≤ n) (i : J) :
    i ∈ (endCoordinates positive hk).val ↔ if positive then i.val < k else n - k ≤ i.val := by
  have hi (j : J) : j ∈ Finset.univ.map (Fin.castLEEmb hk) ↔ j.val < k := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change (∃ a : Fin k, Fin.castLE hk a = j) ↔ j.val < k
    simpa only [Set.mem_range, Set.mem_setOf_eq] using Set.ext_iff.mp (Fin.range_castLE hk) j
  cases positive
  · change i ∈ Finset.univ.map ((Fin.castLEEmb hk).trans Fin.revPerm.toEmbedding) ↔ _
    rw [← Finset.map_map, Finset.mem_map_equiv, hi]
    change n - (i.val + 1) < k ↔ n - k ≤ i.val
    have := i.isLt; omega
  · exact hi i

/-- The highest weights of the first two rows of Lemma 12.4. -/
def symplecticEvenHighestWeight (positive : Bool) (k : ℕ) (i : J) : ℤ :=
  if positive then (if i.val < k then 2 else 0) else (if n - k ≤ i.val then -2 else 0)

/-- The highest weight of the third row of Lemma 12.4. -/
def symplecticBalancedHighestWeight (k : ℕ) (i : J) : ℤ :=
  (if i.val < k then 1 else 0) - (if n - k ≤ i.val then 1 else 0)

local notation "rootTangents[" rot "," hz "]" =>
  (fun a ↦ rootCompactGenerator (I := I) (rot a) (hz a))
local notation "E[" i "," j "]" => Matrix.single i j (1 : ℂ)

private def squarePhaseWeight (positive : Bool) {k : ℕ}
    (i : J) (S : powersetCard J k × powersetCard J k) : ℤ :=
  (if positive then 1 else -1) * ((if i ∈ S.1.val then 1 else 0) + (if i ∈ S.2.val then 1 else 0))

private theorem squareDiagonal_eigenbasis (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hβ : ∀ i : J, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (positive : Bool) (k : ℕ)
    (hV : Module.Finite ℂ V[k])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV (squareRepresentation positive k))
    (i : J) (S : powersetCard J k × powersetCard J k) :
    matrixDifferential e hV (squareRepresentation positive k) hρ E[i,i] (b[k] S) =
      (squarePhaseWeight positive i S : ℂ) • b[k] S := by
  rw [typeC_matrixDifferential_diagonal hV _ hρ e he]
  let w (j : J) : ℤ := if positive then -(if j = i then 1 else 0) else if j = i then 1 else 0
  have hcol (t : ℝ) (j : J) : ((squareMatrix positive) (β i t)).toLin' (Pi.basisFun ℂ J j) =
      Complex.exp ((w j : ℂ) * Complex.I * (t : ℂ)) • Pi.basisFun ℂ J j := by
    cases positive
    · exact typeCCoordinateRotation_weights i t j
    · exact typeC_conjugateCoordinatePhase_weight i t j
  have hsum (s : powersetCard J k) : (∑ a, w (powersetCard.ofFinEmbEquiv.symm s a)) =
      (if positive then -1 else 1 : ℤ) * (if i ∈ s.val then 1 else 0) := by
    cases positive
    · simpa only [w, Bool.false_eq_true, ↓reduceIte, one_mul] using
        typeC_sum_coordinateIndicator k i s
    · simpa only [w, ↓reduceIte, Finset.sum_neg_distrib, neg_one_mul] using
        congrArg Neg.neg (typeC_sum_coordinateIndicator k i s)
  have hd := imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_basis
    (squareMatrix positive) (squareMatrix positive) k k hV hρ (β i) (hβ i)
    (typeCCompactCoordinatePhase_zero i) (Pi.basisFun ℂ J) (Pi.basisFun ℂ J) w w hcol hcol S
  dsimp only at hd
  rw [hsum, hsum] at hd
  cases positive <;> by_cases hS : i ∈ S.1.val <;> by_cases hT : i ∈ S.2.val <;>
    simpa [squarePhaseWeight, squareRepresentation, matrixExteriorTensorRepresentation,
      matrixExteriorTensorProductRepresentation, matrixExteriorTensorOfDegrees, hS, hT] using hd

section PrescribedCoordinates

variable (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
  (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
  (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
  (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
  {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
  (h₀ : ∀ a, γ a 0 = 1)
  (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
  (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
    (c a • symplecticMatrixRootVector (p a) (q a) -
      (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))

omit e he hEntry hβ η γ hγ h₀ p q hpq c hc hExp in

/-- The two signed rows are realized by the highest diagonal tensors in
the exterior square tensors of the defining and conjugate defining actions.

Blueprint: unitary_shimura.type_c_symplectic_petite_table
-/
theorem exists_symplecticEven_petite_with_signedSubset_phaseBounds
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))
    (positive : Bool) (k : ℕ) (hk : k ≤ n) :
    IsSymplecticPhaseBoundedPetiteTableEntry e rootTangents[γ,h₀]
      (symplecticEvenHighestWeight positive k) T[k]
      (if positive then 0 else -2) (if positive then 2 else 0) := by
  classical
  let B := squareMatrix (n := n) positive
  let ρ := squareRepresentation (n := n) positive k
  let hV : Module.Finite ℂ V[k] := Module.Finite.of_basis b[k]
  have hC := contMDiff_symplecticOrthogonalComplexMatrix_entry hEntry
  have hB (i j : J) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ B g i j) := by
    cases positive
    · exact hC i j
    · exact Complex.conjCLE.toContinuousLinearMap.contMDiff.comp (hC i j)
  let hρ : IsSmoothFiniteRepresentation (I := I) hV ρ :=
    isSmoothFiniteRepresentation_matrixExteriorTensor B k hV hB
  have hlevel : HasRepresentationLevelAtMost hV ρ hρ rootTangents[γ,h₀] 2 := by
    apply hasRepresentationLevelAtMost_matrixExteriorTensor_of_weights B k hV hρ γ hγ h₀; intro a
    have h := typeCCompactRootRotation_exteriorWeights k (p a) (q a) (hpq a)
      (γ a) (c a) (hc a) (hExp a)
    cases positive
    · exact h
    · exact conjugateRotation_exteriorWeights k (γ a) h
  let m := symplecticEvenHighestWeight (n := n) positive k
  let S := endCoordinates positive hk
  let v := b[k] (S, S)
  let d := matrixDifferential e hV ρ hρ
  have hv : v ≠ 0 := b[k].ne_zero _
  have hm (i : J) : squarePhaseWeight positive i (S, S) = m i := by
    have hi := mem_endCoordinates positive hk i
    cases positive <;> simp [S, m, squarePhaseWeight, symplecticEvenHighestWeight, hi] <;>
      split_ifs <;> norm_num
  have hD (i : J) : d E[i,i] v = (m i : ℂ) • v := by
    rw [show d E[i,i] v = (squarePhaseWeight positive i (S,S) : ℂ) • v from
      squareDiagonal_eigenbasis e he hβ positive k hV hρ i (S,S), hm]
  have hU (i j : J) (hij : i < j) : d E[i,j] v = 0 := by
    by_contra hv'
    let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
    let : LieRingModule L V[k] := LieRingModule.compLieHom _ d
    let : LieModule ℂ L V[k] := LieModule.compLieHom _ d
    have hw (l : J) : d E[l,l] (d E[i,j] v) = (w l : ℂ) • d E[i,j] v :=
      matrixSingle_lie_of_diagonalWeight m v hD i j l
    obtain ⟨S, hS⟩ := Finsupp.ne_iff.mp (b[k].repr.map_ne_zero_iff.mpr hv')
    have hweight (l : J) : squarePhaseWeight positive l S = w l :=
      Int.cast_injective (eigenvalue_eq_of_basis_coefficient b[k] (d E[l,l])
        (fun T ↦ (squarePhaseWeight positive l T : ℂ))
        (squareDiagonal_eigenbasis e he hβ positive k hV hρ l) _ _ (hw l) S hS)
    have hi := hweight i
    have hj := hweight j
    have hwi : w i = m i + 1 := by simp [w, hij.ne, hij.ne']
    have hwj : w j = m j - 1 := by simp [w, hij.ne, hij.ne']
    rw [hwi] at hi; rw [hwj] at hj
    have hlt : i.val < j.val := hij
    cases positive <;> simp only [squarePhaseWeight, m, symplecticEvenHighestWeight,
      Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hi hj <;>
      split_ifs at hi hj <;> omega
  have hM : v ∈ Representation.invariants (ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ K))) := by
    intro g
    let g₀ : K := ⟨g.val, g.property.2⟩
    exact (squareDiagonalFixed_iff positive k v).mpr (by
        rw [exteriorTensorDiagonalSubspace, Submodule.mem_iInf]; intro a
        have hne : a.val ≠ (S, S) := fun h ↦ a.property (by rw [h])
        change b[k].coord a.val (b[k] (S, S)) = 0
        rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hne])
      g₀ g.property.1
  let w := typeCCompactWeylEquiv (ι := J)
  have ht : Representation.IsIrreducible T[k] :=
    (irreducible_comp_surjective_iff w.toMonoidHom w.surjective _).mpr
      (signedSubsetRepresentation_irreducible k (by simpa using hk))
  have hphase (i : J) (z : ℂ) (hz : (d E[i,i]).HasEigenvalue z) :
      ∃ a : ℤ, (if positive then 0 else -2) ≤ a ∧
        a ≤ (if positive then 2 else 0) ∧ z = (a : ℂ) := by
    obtain ⟨u, hu⟩ := hz.exists_hasEigenvector
    obtain ⟨S, hS⟩ := exists_eigenvalue_eq_basis_value b[k] (d E[i,i])
      (fun S ↦ (squarePhaseWeight positive i S : ℂ))
      (squareDiagonal_eigenbasis e he hβ positive k hV hρ i) u z hu.2 hu.apply_eq_smul
    refine ⟨squarePhaseWeight positive i S, ?_, ?_, hS.symm⟩
    all_goals cases positive <;> simp only [squarePhaseWeight, ↓reduceIte, one_mul,
      neg_one_mul] <;> split_ifs <;> omega
  exact exists_petite_of_highestWeight_and_sphericalMultiplicity rootTangents[γ,h₀] e ρ hV hρ hlevel
    ρ (IntertwiningMap.id ρ) T[k] ht
    (typeCCompactSphericalEquiv_of_fixedEquiv _ (signedSubsetRepresentation k)
      (typeCCompactWeylEquiv (ι := J)).toMonoidHom (signedSubsetRepresentationSelfDual k)
      (squareFixedEquiv positive k))
    m v hv hD hU (if positive then 0 else -2) (if positive then 2 else 0) hphase
    (fun σ _ a hav ↦ ⟨a v, hav, fun g ↦
      (a.isIntertwining ρ σ.ρ (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K) g) v).symm.trans
        (congrArg a (hM g))⟩)

local notation "qW" => (SemidirectProduct.rightHom : SignedPermutation J →* Equiv.Perm J).comp
  (typeCCompactWeylEquiv (ι := J)).toMonoidHom
local notation "T₂[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp qW
omit e he hEntry hβ η γ hγ h₀ p q hpq c hc hExp in

/-- The positive-degree balanced row is realized in the kernel of mixed
exterior contraction. Its full spherical multiplicity is the inflated
two-row representation.

Blueprint: unitary_shimura.type_c_symplectic_petite_table
-/
theorem exists_symplecticBalanced_petite_with_twoRow_phaseBounds
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))
    (k : ℕ) (hk : 2 * (k + 1) ≤ n) :
    IsSymplecticPhaseBoundedPetiteTableEntry e rootTangents[γ,h₀]
      (symplecticBalancedHighestWeight (k + 1)) T₂[k] (-1) 1 := by
  classical
  let m := symplecticBalancedHighestWeight (n := n) (k + 1)
  have hj : k + 1 ≤ n := by omega
  let P := (endCoordinates true hj).val
  let Q := (endCoordinates false hj).val
  have hP (i : J) : i ∈ P ↔ i.val < k + 1 := mem_endCoordinates true hj i
  have hQ (i : J) : i ∈ Q ↔ n - (k + 1) ≤ i.val := mem_endCoordinates false hj i
  have hm (i : J) : m i = (if i ∈ P then 1 else 0) - (if i ∈ Q then 1 else 0) := by
    simp [m, symplecticBalancedHighestWeight, hP, hQ]
  obtain ⟨hpos, hneg⟩ :
      Finset.univ.filter (fun i : J ↦ m i = 1) = P ∧
      Finset.univ.filter (fun i : J ↦ m i = -1) = Q := by
    constructor <;> ext i <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, m,
        symplecticBalancedHighestWeight, hP, hQ] <;> split_ifs <;> omega
  have hcardP : P.card = k + 1 := (endCoordinates true hj).property
  have hcardQ : Q.card = k + 1 := (endCoordinates false hj).property
  have hm_bound (i : J) : m i = -1 ∨ m i = 0 ∨ m i = 1 := by
    rw [hm]
    split_ifs <;> norm_num
  have hm_dom : Antitone m := by
    intro i j h
    have h' : i.val ≤ j.val := h
    dsimp [m, symplecticBalancedHighestWeight]
    split_ifs <;> omega
  let ρ := symplecticCompactMixedExteriorTensorRepresentation (ι := J) (k + 1)
  let V := V[k + 1]
  letI hV : Module.Finite ℂ V := Module.Finite.of_basis b[k + 1]
  obtain ⟨hρ, hl⟩ := exists_smooth_level_two_symplecticCompactMixedExteriorTensor (k + 1)
    hV hEntry γ hγ h₀ (fun a ↦
      typeCCompactRootRotation_exteriorWeights (k + 1) (p a) (q a) (hpq a)
        (γ a) (c a) (hc a) (hExp a))
  let d := matrixDifferential e hV ρ hρ
  have hdiag (i : J) (x : V) :=
    typeC_matrixDifferential_diagonal hV ρ hρ e he i x
  obtain ⟨v, hv, hvker, hvD, hvU⟩ :=
    exists_typeC_mixedExterior_highestWeight_basis k hV hρ hβ d hdiag m hm_bound hm_dom
      (hpos.symm ▸ hcardP) (hneg.symm ▸ hcardQ)
  let B := (typeC_mixedExteriorTensorContraction (ι := J) k).ker
  let τ := B.toRepresentation
  let j : Representation.IntertwiningMap τ ρ :=
    ⟨B.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  have hq : Function.Surjective qW :=
    SemidirectProduct.rightHom_surjective.comp (typeCCompactWeylEquiv (ι := J)).surjective
  have ht : Representation.IsIrreducible T₂[k] :=
    (irreducible_comp_surjective_iff qW hq _).mpr (twoRowDeletionKernel_irreducible
      (by simpa using hk))
  have hphase (i : J) (z : ℂ) (hz : (d E[i,i]).HasEigenvalue z) :
      ∃ a : ℤ, -1 ≤ a ∧ a ≤ 1 ∧ z = (a : ℂ) := by
    obtain ⟨u, hu⟩ := hz.exists_hasEigenvector
    let a (S : powersetCard J (k + 1) × powersetCard J (k + 1)) : ℤ :=
      (if i ∈ S.2.val then 1 else 0) - (if i ∈ S.1.val then 1 else 0)
    obtain ⟨S, hS⟩ := exists_eigenvalue_eq_basis_value b[k+1] (d E[i,i])
      (fun S ↦ (a S : ℂ)) (fun S ↦ by
        rw [hdiag, typeC_mixedExteriorTensor_differential_phase_basis
          (k + 1) hV hρ i (hβ i) S.1 S.2, smul_smul]
        change (Complex.I * (-Complex.I * (a S : ℂ))) • b[k+1] S = (a S : ℂ) • b[k+1] S
        congr 1
        simp [← mul_assoc]) u z hu.2 hu.apply_eq_smul
    refine ⟨a S, ?_, ?_, hS.symm⟩
    all_goals dsimp only [a]; split_ifs <;> omega
  refine exists_petite_of_highestWeight_and_sphericalMultiplicity rootTangents[γ,h₀] e ρ hV hρ hl
    τ j T₂[k] ht (typeCCompactMixedContractionKernelSphericalEquiv k)
    m ⟨v, hvker⟩ hv hvD hvU (-1) 1 hphase ?_
  intro υ hυ a haw
  let dυ := matrixDifferential e inferInstance υ.ρ hυ
  letI : LieRingModule L υ := LieRingModule.compLieHom _ dυ
  letI : LieModule ℂ L υ := LieModule.compLieHom _ dυ
  have haD (i : J) : dυ E[i,i] (a v) = (m i : ℂ) • a v := by
    have H := complexifiedFiniteRepresentationDifferential_natural_of_intertwining
      inferInstance hV υ.ρ ρ hυ hρ a.toLinearMap (a.isIntertwining ρ υ.ρ) (e.symm E[i,i]) v
    exact H.symm.trans ((congrArg a (hvD i)).trans (map_smul a _ _))
  have hsum : ∑ i, m i = 0 := by
    simp_rw [hm, Finset.sum_sub_distrib]
    simpa using sub_eq_zero.mpr
      (congrArg (fun k : ℕ ↦ (k : ℤ)) (hcardP.trans hcardQ.symm))
  obtain ⟨u, _, hu, hD⟩ := exists_matrix_zeroWeight_of_total_zero
    m hsum ⊤ (a v) haw (by trivial) haD
  refine ⟨u, hu, typeC_cartanFixed_of_zeroPhaseWeight inferInstance υ.ρ hυ hβ u (fun i ↦ ?_)⟩
  have hi : dυ E[i,i] u = 0 := hD i
  rw [typeC_matrixDifferential_diagonal inferInstance υ.ρ hυ e he] at hi
  exact (smul_eq_zero.mp hi).resolve_left Complex.I_ne_zero

omit e he hEntry hβ η γ hγ h₀ p q hpq c hc hExp in

/-- The degree-zero row gives the trivial compact type and the trivial
representation of the Weyl group.

Blueprint: unitary_shimura.type_c_symplectic_petite_table
-/
theorem exists_symplecticZero_petite_with_trivialWeyl
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a)))) :
    IsSymplecticPetiteTableEntry e rootTangents[γ,h₀] (symplecticBalancedHighestWeight 0)
      (Representation.trivial ℂ W ℂ) := by
  obtain ⟨τ, hτ, hi, hm, hp, ⟨f⟩, _⟩ := exists_symplecticEven_petite_with_signedSubset_phaseBounds
    e he hEntry hβ γ hγ h₀ p q hpq c hc hExp true 0 (Nat.zero_le n)
  have h : symplecticEvenHighestWeight (n := n) true 0 = symplecticBalancedHighestWeight 0 := by
    funext i; simp [symplecticEvenHighestWeight, symplecticBalancedHighestWeight, i.isLt.not_ge]
  let z := signedSubsetZeroEquivTrivial_of_fintype (ι := J)
  exact ⟨τ, hτ, hi, h ▸ hm, hp, ⟨f.trans (Representation.Equiv.mk z.toLinearEquiv
    (fun w ↦ z.isIntertwining' (typeCCompactWeylEquiv w)))⟩⟩

/-- The weight of a compact type in the table is one of the two signed
weights in degree at most $n$ or the balanced weight in degree at most $n/2$. -/
def IsSymplecticRelevantWeight (m : J → ℤ) : Prop :=
  (∃ (positive : Bool) (k : ℕ), k ≤ n ∧ m = symplecticEvenHighestWeight positive k) ∨
  (∃ k, 2 * k ≤ n ∧ m = symplecticBalancedHighestWeight k)

/-- Nonnegativity on the family in Lemma 12.4 means nonnegativity
on each of its compact isotypic subspaces. The isotypic subspace of
$\tau$ is the sum of the images of all compact intertwiners from $\tau$. -/
def IsNonnegativeOnSymplecticPetiteFamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) (ρ : Representation ℂ K V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ),
    Representation.IsIrreducible τ.ρ →
    (∃ m, IsSymplecticRelevantWeight m ∧ HasSymplecticCompactHighestWeight (I := I) e τ hτ m) →
    ∀ v ∈ (⨆ j : Representation.IntertwiningMap τ.ρ ρ, j.toLinearMap.range), 0 ≤ (B v v).re

end PrescribedCoordinates

end Realization

section HighestWeightTuples

private theorem mem_iff_sub_card_le {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P i → P j) (i : Fin n) :
    P i ↔ n - (Finset.univ.filter P).card ≤ i.val := by
  have h := Fin.lt_card_filter_univ_iff_apply_of_imp (j := i) (fun j ↦ ¬P j)
    (fun l j hjl hl hj ↦ hl (hP j l hjl hj))
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) P
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have hcard : (Finset.univ.filter fun j ↦ ¬P j).card = n - (Finset.univ.filter P).card := by omega
  change i.val < (Finset.univ.filter fun j ↦ ¬P j).card ↔ ¬P i at h
  rw [hcard] at h
  simpa only [not_lt, not_not] using (not_congr h).symm

/-- A dominant tuple with entries zero, one, and minus one, with equal
positive and negative supports, is a balanced highest weight.

Blueprint: unitary_shimura.type_c_spherical_highest_weight_exhaustion
-/
theorem exists_symplecticBalancedHighestWeight_of_antitone {n : ℕ} (m : Fin n → ℤ)
    (hm : Antitone m) (hw : ∀ i, m i = -1 ∨ m i = 0 ∨ m i = 1)
    (he : (Finset.univ.filter fun i ↦ m i = 1).card = (Finset.univ.filter fun i ↦ m i = -1).card) :
    ∃ k, 2 * k ≤ n ∧ m = symplecticBalancedHighestWeight k := by
  classical
  let P := Finset.univ.filter fun i ↦ m i = 1
  let Q := Finset.univ.filter fun i ↦ m i = -1
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun i hi hj ↦ by
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    omega
  have hc : (P ∪ Q).card ≤ n := by simpa using Finset.card_le_univ (P ∪ Q)
  rw [Finset.card_union_of_disjoint hd, ← show P.card = Q.card from he] at hc
  refine ⟨P.card, by omega, ?_⟩
  funext i
  have hp := Fin.lt_card_filter_univ_iff_apply_of_imp (j := i) (fun j ↦ m j = 1)
    (fun l j hjl hl ↦ by
    have h₁ := hm hjl
    have h₂ := hw j
    omega)
  have hq := mem_iff_sub_card_le (fun j ↦ m j = -1) (fun j l hjl hj ↦ by
    have h₁ := hm hjl
    have h₂ := hw l
    omega) i
  change i.val < P.card ↔ m i = 1 at hp; change m i = -1 ↔ n - Q.card ≤ i.val at hq
  rw [← show P.card = Q.card from he] at hq
  have h₁ := hw i
  simp only [symplecticBalancedHighestWeight]
  split_ifs <;> omega

end HighestWeightTuples

section LinearExhaustion

/-- The three linear symplectic families exhaust the highest weights of
irreducible compact representations with a spherical multiplicity and the
long and short level-two bounds.

Blueprint: unitary_shimura.type_c_spherical_highest_weight_exhaustion
-/
theorem exists_symplecticRelevantWeight_of_spherical_phase_bounds
    [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
    (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    [Representation.IsIrreducible τ.ρ]
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
      (Z i)).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : J, i ≠ j → ℝ → K)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hf : Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) τ.ρ)) :
    ∃ m, IsSymplecticRelevantWeight m ∧ HasSymplecticCompactHighestWeight e τ hτ m := by
  classical
  let hV : Module.Finite ℂ τ := inferInstance
  let D (i : J) := finiteRepresentationDifferential hV τ.ρ hτ (Z i)
  let F := (complexifiedFiniteRepresentationLieHom hV τ.ρ hτ).comp e.symm.toLieHom
  let R : Representation ℂ ↥(A ⊓ K) τ := τ.ρ.comp (Subgroup.inclusion inf_le_right)
  let : Finite ↥(A ⊓ K) := finite_typeCCompactCartanIntersection
  obtain ⟨u₀, hu₀₀, hu₀⟩ :=
    exists_ne_zero_fixed_of_nontrivial_compactMultiplicity A K τ.ρ hf
  let B := {m : J → ℤ // (∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2) ∧ ∀ i j, |m i - m j| ≤ 2}
  let Q (m : J → ℤ) := ⨅ i, (D i).eigenspace (-Complex.I * (m i : ℂ))
  have hfix : R.invariants = ⨆ m : B, Q m.val :=
    typeC_spherical_fixed_eq_iSup_phaseWeights_of_level_two hV τ.ρ hτ hs hl α hsα h0α hα hlα
  obtain ⟨b, hb⟩ : ∃ b : B, Q b.val ≠ ⊥ := not_forall.mp fun h ↦
    hu₀₀ ((Submodule.mem_bot ℂ).mp ((hfix.trans (iSup_eq_bot.mpr h)) ▸ hu₀))
  obtain ⟨u, huQ, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hphase (i : J) : D i u = (-Complex.I * (b.val i : ℂ)) • u :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp huQ i)
  let : LieRingModule L τ := LieRingModule.compLieHom _ F
  let : LieModule ℂ L τ := LieModule.compLieHom _ F
  let : LieModule.IsIrreducible ℂ L τ :=
    isIrreducible_finiteRepresentationDifferential_of_lieEquiv hV τ.ρ hτ e
  have hweight (b' : J → ℤ) (x : τ) :
      (∀ i, F (Matrix.single i i 1) x = (b' i : ℂ) • x) ↔
      (∀ i, D i x = (-Complex.I * (b' i : ℂ)) • x) := by
    apply forall_congr'; intro i
    rw [typeC_matrixDifferential_diagonal hV τ.ρ hτ e he,
      ← eq_inv_smul_iff₀ Complex.I_ne_zero, Complex.inv_I, smul_smul]
  have hlevel (b' : J → ℤ) (x : τ) (hx : x ≠ 0)
      (hDx : ∀ i, F (Matrix.single i i 1) x = (b' i : ℂ) • x) :=
    typeC_integralPhaseWeight_level_bounds hV τ.ρ hτ hs hl α hsα h0α hα hlα
      b' x hx ((hweight _ _).mp hDx)
  by_cases hz : b.val = 0
  · have huD : ∀ i, F (Matrix.single i i 1) u = (((0 : J → ℤ) i : ℤ) : ℂ) • u :=
      (hweight 0 u).mpr (fun i ↦ by simpa [hz] using hphase i)
    let a (i : J) : ℝ := -(i.val : ℝ)
    have ha : StrictAnti a := fun i j hij ↦ neg_lt_neg (by
      exact_mod_cast (show i.val < j.val from hij))
    have hlevels (w : J → ℤ) (x : τ) (hx : x ≠ 0)
        (hw : ∀ i, F (Matrix.single i i 1) x = (w i : ℂ) • x) :
        (∀ i, |w i| ≤ 2) ∧ (∀ i j, |w i - w j| ≤ 2) ∧ ∑ i, w i = 0 := by
      obtain ⟨hb, hd⟩ := hlevel w x hx hw
      exact ⟨hb, hd, by
        simpa using matrix_diagonalWeight_total_eq w 0 x u hx hu₀ hw huD⟩
    let S : Set (J → ℤ) := {m | ∃ v : τ, v ≠ 0 ∧ ∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v}
    have hS : S.Finite := by
      refine (Set.Finite.pi fun _ : J ↦ (Finset.Icc (-2 : ℤ) 2).finite_toSet).subset ?_
      rintro m ⟨v, hv, hw⟩; intro i _; exact Finset.mem_Icc.mpr (abs_le.mp ((hlevels m v hv hw).1 i))
    let f (m : J → ℤ) : ℝ := ∑ i, a i * (m i : ℝ)
    obtain ⟨m, ⟨v, hv, hw⟩, hmax⟩ := Set.exists_max_image S f hS ⟨0, u, hu₀, huD⟩
    have hkill (i j : J) (hij : i < j) : ⁅Matrix.single i j (1 : ℂ), v⁆ = 0 := by
      by_contra hne
      let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
      have hm := hmax w ⟨_, hne, matrixSingle_lie_of_diagonalWeight m v hw i j⟩
      have hf : f w = f m + a i - a j := by
        simp only [f, w, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub,
          mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp [Pi.single_apply, mul_ite]
      rw [hf] at hm; linarith [ha hij]
    have hdom : Antitone m := by
      intro i j hij
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      have hT := TauCeti.isSl2Triple_matrix_single (S := ℂ) i j hlt.ne
      have hp : hT.HasPrimitiveVectorWith v ((m i - m j : ℤ) : ℂ) := by
        refine ⟨hv, ?_, hkill i j hlt⟩
        rw [sub_lie, hw, hw, Int.cast_sub, sub_smul]
      obtain ⟨r, hr⟩ := hp.exists_nat
      have hr' : m i - m j = (r : ℤ) := by exact_mod_cast hr
      omega
    obtain ⟨hb, hd, ht⟩ := hlevels m v hv hw
    obtain ⟨k, hk, rfl⟩ := exists_symplecticBalancedHighestWeight_of_antitone m hdom
      (typeC_phaseWeight_entries_of_sum_eq_zero m hb hd ht)
      (typeC_phaseWeight_card_supports_of_sum_eq_zero m hb hd ht)
    exact ⟨_, Or.inr ⟨k, hk, rfl⟩, v, hv, hw, hkill⟩
  · let s : Equiv.Perm J := Tuple.sort (fun i ↦ (OrderDual.toDual (b.val i) : ℤᵒᵈ))
    let m := b.val ∘ s
    have hm : Antitone m := Tuple.monotone_sort (fun i ↦ (OrderDual.toDual (b.val i) : ℤᵒᵈ))
    obtain ⟨g, hg⟩ := typeCCompactNormalizerSignedPermutation_surjective
      (SemidirectProduct.inr s.symm)
    let inc : ↥(K ⊓ Subgroup.normalizer (A : Set (Matrix.symplecticGroup J ℝ))) →* ↥K :=
      Subgroup.inclusion inf_le_left
    let v := τ.ρ (inc g) u
    have hv : v ≠ 0 :=
      (LinearMap.GeneralLinearGroup.toLinearEquiv (Representation.asGroupHom τ.ρ (inc g))).map_ne_zero_iff.mpr hu₀
    have hDv (i : J) : D i v = (-Complex.I * (m i : ℂ)) • v := by
      have h := typeC_normalizer_maps_jointPhaseWeight hV τ.ρ hτ hs g b.val u hphase i
      dsimp only at h
      have hg' : (typeCCompactNormalizerSignedPermutation g).right = s.symm := by rw [hg]; rfl
      rw [hg', Equiv.symm_symm] at h; exact h
    have hD' := (hweight m v).mpr hDv
    have hnonzero : ∃ i, m i ≠ 0 := by
      by_contra! h
      apply hz; funext i; simpa [m] using h (s.symm i)
    obtain ⟨i, hi⟩ := hnonzero
    let pos := decide (m i = 2)
    have hmi : m i = -2 ∨ m i = 0 ∨ m i = 2 := b.property.1 (s i)
    have hiValue : m i = if pos then 2 else -2 := by
      by_cases h : m i = 2 <;> simp [pos, h] <;> omega
    have hentries (j : J) : m j = 0 ∨ m j = if pos then 2 else -2 := by
      have hmj : m j = -2 ∨ m j = 0 ∨ m j = 2 := b.property.1 (s j)
      have hd := abs_le.mp (b.property.2 (s i) (s j))
      change -2 ≤ m i - m j ∧ m i - m j ≤ 2 at hd
      cases hp : pos <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hiValue ⊢ <;>
        rcases hmj with hmj | hmj | hmj <;> omega
    have hpos : ∃ i, m i = if pos then 2 else -2 := ⟨i, hiValue⟩
    have hU (i j : J) (hij : i < j) : F (Matrix.single i j 1) v = 0 := by
      by_contra hv'
      exact typeC_signedRootShift_violates_phaseLevel pos m hentries hpos i j hij.ne (hm hij.le)
        (hlevel _ _ hv' (matrixSingle_lie_of_diagonalWeight m v hD' i j))
    let support := Finset.univ.filter fun j ↦ m j ≠ 0
    have hk : support.card ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hmk : m = symplecticEvenHighestWeight pos support.card := by
      funext j
      cases hp : pos <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hentries
      ·
        have hj := mem_iff_sub_card_le (fun l ↦ m l ≠ 0)
          (fun l t hlt hl ↦ by have := hm hlt; have := hentries l; omega) j
        change m j ≠ 0 ↔ n - support.card ≤ j.val at hj
        have := hentries j
        change m j = if n - support.card ≤ j.val then -2 else 0
        split_ifs <;> omega
      · have hj := Fin.lt_card_filter_univ_iff_apply_of_imp (j := j) (fun l ↦ m l ≠ 0)
          (fun l t hlt hl ↦ by have := hm hlt; have := hentries l; omega)
        change j.val < support.card ↔ m j ≠ 0 at hj
        have := hentries j
        change m j = if j.val < support.card then 2 else 0
        split_ifs <;> omega
    exact ⟨m, Or.inl ⟨pos, support.card, hk, hmk⟩, v, hv, hD', hU⟩

variable
  [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin n))]

local notation "w" => (typeCCompactWeylEquiv (ι := J)).toMonoidHom
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp w
local notation "T₂[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (SemidirectProduct.rightHom.comp w)

/-- The highest weight of a table representative determines its entire
spherical multiplicity on the actual normalizer quotient.

Blueprint: unitary_shimura.type_c_spherical_highest_weight_exhaustion
-/
theorem typeC_sphericalMultiplicity_equiv_of_highestWeight_table
    {η X : Type*} [AddCommGroup X] [Module ℂ X] {R : η → GroupLieAlgebra I K}
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L)
    (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    [Representation.IsIrreducible τ.ρ] {m : J → ℤ}
    (hτm : HasSymplecticCompactHighestWeight e τ hτ m)
    {t : Representation ℂ _ X} (H : IsSymplecticPetiteTableEntry e R m t) :
    Nonempty ((F[τ.ρ]).Equiv t) := by
  obtain ⟨σ, hσ, hi, ⟨x, hx, hxD, hxU⟩, _, ⟨g⟩⟩ := H
  letI := hi
  obtain ⟨v, hv, hvD, hvU⟩ := hτm
  let D := (complexifiedFiniteRepresentationLieHom inferInstance τ.ρ hτ).comp e.symm.toLieHom
  let F := (complexifiedFiniteRepresentationLieHom inferInstance σ.ρ hσ).comp e.symm.toLieHom
  let : LieRingModule L τ := LieRingModule.compLieHom τ D
  let : LieRingModule L σ := LieRingModule.compLieHom σ F
  let : LieModule ℂ L τ := LieModule.compLieHom τ D
  let : LieModule ℂ L σ := LieModule.compLieHom σ F
  let : LieModule.IsIrreducible ℂ L τ :=
    isIrreducible_finiteRepresentationDifferential_of_lieEquiv inferInstance τ.ρ hτ e
  let : LieModule.IsIrreducible ℂ L σ :=
    isIrreducible_finiteRepresentationDifferential_of_lieEquiv inferInstance σ.ρ hσ e
  let a (i : J) : ℝ := -(i.val : ℝ)
  let α (ij : {ij : J × J // ij.2 < ij.1}) : ℂ := (a ij.val.2 : ℂ) - (a ij.val.1 : ℂ)
  have hα (ij : {ij : J × J // ij.2 < ij.1}) : 0 < (α ij).re := by
    simp only [α, a, Complex.sub_re, Complex.ofReal_re]
    exact sub_pos.mpr (neg_lt_neg (by
      exact_mod_cast (show ij.val.2.val < ij.val.1.val from ij.property)))
  obtain ⟨f, _⟩ := exists_lieModuleEquiv_of_same_highestWeight
    matrixStrictLower matrixUpperTriangular matrixStrictLower_sup_upperTriangular
    _ α hα (matrixStrictLower_le_iSup_diagonal a) _ v x hv hx
    (matrixDiagonal_lie_of_diagonalWeight a m v hvD)
    (matrixDiagonal_lie_of_diagonalWeight a m x hxD) (fun B hB ↦
      ⟨∑ i, B i i * (m i : ℂ), matrixUpperTriangular_lie_of_diagonalWeight m v hvD hvU B hB,
        matrixUpperTriangular_lie_of_diagonalWeight m x hxD hxU B hB⟩)
  let a := representationEquivOfComplexifiedDifferential inferInstance inferInstance
    τ.ρ σ.ρ hτ hσ e f.toLinearEquiv (fun X y ↦ f.map_lie X y)
  exact ⟨(compactMultiplicityRepresentationCongr (trivial_comp_cartan_inclusion A K) a).trans g⟩


end LinearExhaustion

end CompactTypes

end Langlands.RealCoveringGroups
