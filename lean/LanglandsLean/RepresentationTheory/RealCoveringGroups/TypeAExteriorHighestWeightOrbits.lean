import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactExteriorDegrees

/-! # Compact orbits of orthogonal exterior highest-weight vectors -/

noncomputable section

open Module Set
open scoped ContDiff Manifold Pointwise TensorProduct

namespace Langlands.RealCoveringGroups

/-- The weight with first `k` coordinates equal to two, with the
specified sign on the final coordinate of the rank-`l` compact torus.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
def typeAExteriorHighestWeight {l : ℕ} (k : ℕ) (negativeLast : Bool)
    (i : Fin l) : ℤ :=
  if i.val < k then
    if negativeLast = true ∧ i.val + 1 = l then -2 else 2
  else 0

/-- The weights prescribed in Lemma 12.1 satisfy the dominance and degree
conditions for the orthogonal exterior highest-weight calculation.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem typeAExteriorHighestWeight_properties {l k : ℕ} (hk : k ≤ l)
    (negativeLast : Bool) :
    let m := typeAExteriorHighestWeight (l := l) k negativeLast
    (∀ i, |m i| ≤ 2) ∧
      (∀ i j, i < j → |m j| ≤ m i) ∧
      (negativeLast = false → ∀ i, 0 ≤ m i) ∧
      k = (Finset.univ.filter fun i ↦ m i ≠ 0).card ∧
      k = (Finset.univ.filter fun i ↦ |m i| = 2).card := by
  intro m
  have habs (i : Fin l) : |m i| = if i.val < k then 2 else 0 := by
    dsimp [m, typeAExteriorHighestWeight]
    split_ifs <;> norm_num
  have hcard : (Finset.univ.filter fun i : Fin l ↦ i.val < k).card = k := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hk]
  have hsupport : (Finset.univ.filter fun i ↦ m i ≠ 0) =
      Finset.univ.filter fun i : Fin l ↦ i.val < k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, m, typeAExteriorHighestWeight]
    split_ifs <;> norm_num <;> omega
  have htwo : (Finset.univ.filter fun i ↦ |m i| = 2) =
      Finset.univ.filter fun i : Fin l ↦ i.val < k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, habs]
    split_ifs <;> norm_num <;> omega
  refine ⟨fun i ↦ by rw [habs]; split_ifs <;> norm_num, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : i.val < j.val := hij
    have hi : i.val + 1 ≠ l := by omega
    rw [habs]
    change (if j.val < k then (2 : ℤ) else 0) ≤ typeAExteriorHighestWeight k negativeLast i
    simp only [typeAExteriorHighestWeight, hi, and_false, if_false]
    split_ifs <;> omega
  · intro h i
    change 0 ≤ typeAExteriorHighestWeight k negativeLast i
    simp only [typeAExteriorHighestWeight, h, Bool.false_eq_true, false_and, if_false]
    split_ifs <;> norm_num
  · rw [hsupport, hcard]
  · rw [htwo, hcard]

attribute [local instance] LieRing.ofAssociativeRing

variable {E H J ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Fintype J] [DecidableEq J] [LinearOrder J] [Fintype ι]
  {opp : J → J}

local notation "K" => Matrix.specialOrthogonalGroup J ℝ
local notation "𝔨ℂ" => (ℂ ⊗[ℝ] GroupLieAlgebra I K)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "U[" k "]" => (W[k] ⊗[ℂ] W[k])

variable [TopologicalSpace ↥(Matrix.specialOrthogonalGroup J ℝ)]
  [ChartedSpace H ↥(Matrix.specialOrthogonalGroup J ℝ)]
  [LieGroup I ∞ ↥(Matrix.specialOrthogonalGroup J ℝ)]
  [IsTopologicalGroup ↥(Matrix.specialOrthogonalGroup J ℝ)]
  [T2Space ↥(Matrix.specialOrthogonalGroup J ℝ)] [CompactSpace ↥(Matrix.specialOrthogonalGroup J ℝ)]

local instance typeAExteriorHighestWeightOrbitsRealModule (k : ℕ) : Module ℝ U[k] :=
  Module.restrictScalars ℝ ℂ _
local instance typeAExteriorHighestWeightOrbitsScalarTower (k : ℕ) : IsScalarTower ℝ ℂ U[k] :=
  IsScalarTower.restrictScalars ℝ ℂ _

local instance typeAExteriorHighestWeightOrbitsSpanAddCommGroup (k : ℕ) (x : U[k]) :
    AddCommGroup ↥(compactExteriorTensorOrbitSpan k x).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := U[k]) _

local instance typeAExteriorHighestWeightOrbitsRotationLieGroup : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- For each dominant weight supported on coordinates of absolute value two,
the compact orbit of the corresponding exterior basis tensor is irreducible.
The weight and the positive root equations are for the actual differentiated
action in paired coordinates.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_typeAExteriorOrbit_highestWeight
    (hopp : Function.Involutive opp) (p : ι ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (m : ι → ℤ) (hm : ∀ i, |m i| ≤ 2)
    (hdom : ∀ i j, h (p j) < h (p i) → |m j| ≤ m i)
    (hodd : ∀ x, opp x = x → ∀ i, 0 ≤ m i)
    (k : ℕ) (hr : k = (Finset.univ.filter fun i ↦ m i ≠ 0).card)
    (hs : k = (Finset.univ.filter fun i ↦ |m i| = 2).card)
    (b : Basis J ℂ (J → ℂ)) (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) (hU : Module.Finite ℂ U[k])
    (hσ : IsSmoothFiniteRepresentation (I := I) hU (compactExteriorTensorRepresentation k)) :
    let B := Basis.tensorProduct (b.exteriorPower k) (b.exteriorPower k)
    let D := (complexifiedFiniteRepresentationLieHom hU _ hσ).comp e.symm.toLieHom
    let R := orthogonalPairingRootVector opp hopp
    (∀ i ST, D (R (p i) (p i)) (B ST) =
      (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B ST) →
    ∃ ST : powersetCard J k × powersetCard J k,
      let P := compactExteriorTensorOrbitSpan k (B ST)
      Representation.IsIrreducible (k := ℂ) (G := ↥K) (V := ↥P.toSubmodule) P.toRepresentation ∧
      (∀ i, D (R (p i) (p i)) (B ST) = (m i : ℂ) • B ST) ∧
      ∀ x y, h y < h x → D (R x y) (B ST) = 0 := by
  intro B D R hD
  obtain ⟨ST, hST, hweight, hline, hraise⟩ :=
    exists_orthogonalExterior_highestWeight_line (U := U[k]) hopp p h hh hinj hpos hsurj
      m hm hdom hodd k k hr hs B D (fun i ST ↦ hD i ST)
  let X (i : ι) := e.symm (R (p i) (p i))
  exact ⟨ST, isIrreducible_of_complexified_weight_line hU _ hσ X
    (fun i ↦ (m i : ℂ)) (B ST) hST hweight hline _ rfl, hweight, hraise⟩

set_option backward.isDefEq.respectTransparency false in
/-- In the paired differential realization, the irreducible exterior orbit
exists for each prescribed sign of the last coordinate in Lemma 12.1.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_typeAExteriorOrbit_prescribedHighestWeight {l : ℕ}
    (hopp : Function.Involutive opp) (p : Fin l ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (horder : StrictAnti (h ∘ p)) (k : ℕ) (hk : k ≤ l) (negativeLast : Bool)
    (hε : (∃ x, opp x = x) → negativeLast = false)
    (b : Basis J ℂ (J → ℂ)) (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) (hU : Module.Finite ℂ U[k])
    (hσ : IsSmoothFiniteRepresentation (I := I) hU (compactExteriorTensorRepresentation k)) :
    let B := Basis.tensorProduct (b.exteriorPower k) (b.exteriorPower k)
    let D := (complexifiedFiniteRepresentationLieHom hU _ hσ).comp e.symm.toLieHom
    let R := orthogonalPairingRootVector opp hopp
    (∀ i ST, D (R (p i) (p i)) (B ST) =
      (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B ST) →
    ∃ ST : powersetCard J k × powersetCard J k,
      let P := compactExteriorTensorOrbitSpan k (B ST)
      Representation.IsIrreducible (k := ℂ) (G := ↥K) (V := ↥P.toSubmodule) P.toRepresentation ∧
      (∀ i, D (R (p i) (p i)) (B ST) =
        (typeAExteriorHighestWeight k negativeLast i : ℂ) • B ST) ∧
      ∀ x y, h y < h x → D (R x y) (B ST) = 0 := by
  obtain ⟨hm, hdom, hnonneg, hr, hs⟩ := typeAExteriorHighestWeight_properties hk negativeLast
  exact exists_typeAExteriorOrbit_highestWeight hopp p h hh hinj hpos hsurj
    (typeAExteriorHighestWeight k negativeLast) hm
    (fun i j hij ↦ hdom i j (lt_of_not_ge (fun hji ↦
      (not_le_of_gt hij) (horder.antitone hji))))
    (fun x hx ↦ hnonneg (hε ⟨x, hx⟩)) k hr hs b e hU hσ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The paired wedge is supported on the planes of the prescribed highest weight.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_typeAExteriorOrbit_isotropicPairs_prescribedHighestWeight_with_support {l : ℕ}
    (hopp : Function.Involutive opp) (p : Fin l ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (horder : StrictAnti (h ∘ p)) (k : ℕ) (hk : k ≤ l) (negativeLast : Bool)
    (hε : (∃ x, opp x = x) → negativeLast = false)
    (b : Basis J ℂ (J → ℂ)) (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) (hU : Module.Finite ℂ U[k])
    (hσ : IsSmoothFiniteRepresentation (I := I) hU (compactExteriorTensorRepresentation k)) :
    let B := Basis.tensorProduct (b.exteriorPower k) (b.exteriorPower k)
    let D := (complexifiedFiniteRepresentationLieHom hU _ hσ).comp e.symm.toLieHom
    let R := orthogonalPairingRootVector opp hopp
    (∀ i ST, D (R (p i) (p i)) (B ST) =
      (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B ST) →
    (∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i)))) →
    ∃ (q : Fin k × Bool ↪ J) (c : Fin k → ℂ) (s : Fin k → Fin l), (∀ i, c i * c i = -1) ∧
      (∀ i, typeAExteriorHighestWeight k negativeLast (s i) ≠ 0 ∧
        q (i, false) = p (s i) ∧ q (i, true) = opp (p (s i))) ∧
      let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
      let P := compactExteriorTensorOrbitSpan k x
      Representation.IsIrreducible (k := ℂ) (G := ↥K) (V := ↥P.toSubmodule) P.toRepresentation ∧
      (∀ i, D (R (p i) (p i)) x = (typeAExteriorHighestWeight k negativeLast i : ℂ) • x) ∧
      ∀ i j, h j < h i → D (R i j) x = 0 := by
  intro B D R hD hb
  obtain ⟨ST, hirr, hweight, hraise⟩ := exists_typeAExteriorOrbit_prescribedHighestWeight
    hopp p h hh hinj hpos hsurj horder k hk negativeLast hε b e hU hσ hD
  obtain ⟨hm, _, _, hr, hs⟩ := typeAExteriorHighestWeight_properties hk negativeLast
  have hpq (i j : Fin l) : p i ≠ opp (p j) := by
    intro he
    have he' := congrArg h he
    change h (p i) = h (opp (p j)) at he'
    rw [hh] at he'
    linarith [hpos i, hpos j]
  have hST (i : Fin l) :
      orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i =
        typeAExteriorHighestWeight k negativeLast i := by
    have he : (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B ST =
        (typeAExteriorHighestWeight k negativeLast i : ℂ) • B ST :=
      (hD i ST).symm.trans (hweight i)
    exact Int.cast_injective (smul_left_injective ℂ (m := B ST) (B.ne_zero ST) he)
  obtain ⟨q, a, c, s, hc, hsupport, hv⟩ :=
    exists_coordinatePairWedge_of_equal_exterior_degrees_with_support
    p (opp ∘ p) p.injective (hopp.injective.comp p.injective) hpq b hb
    (typeAExteriorHighestWeight k negativeLast) hm k hr hs ST.1 ST.2 hST
  let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
  change B ST = (a * a) • x at hv
  have ha : a * a ≠ 0 := fun hz ↦ B.ne_zero ST (by simpa only [hz, zero_smul] using hv)
  have hspan : compactExteriorTensorOrbitSpan k (B ST) = compactExteriorTensorOrbitSpan k x := by
    apply Subrepresentation.toSubmodule_injective
    change Submodule.span ℂ (range fun g : K ↦ compactExteriorTensorRepresentation k g (B ST)) =
      Submodule.span ℂ (range fun g : K ↦ compactExteriorTensorRepresentation k g x)
    simp_rw [hv, map_smul, Set.range_smul]
    exact Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr ha)
  let Irreducible (S : Subrepresentation (compactExteriorTensorRepresentation (ι := J) k)) : Prop :=
    letI : AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) (M := U[k]) S.toSubmodule
    Representation.IsIrreducible (k := ℂ) (G := ↥K) (V := ↥S.toSubmodule) S.toRepresentation
  have hI : Irreducible (compactExteriorTensorOrbitSpan k (B ST)) := hirr
  have hIx : Irreducible (compactExteriorTensorOrbitSpan k x) :=
    Eq.mp (congrArg Irreducible hspan) hI
  refine ⟨q, c, s, hc, hsupport, hIx, ?_, ?_⟩
  · intro i
    apply smul_right_injective _ ha
    have he := hweight i
    rw [hv, map_smul, smul_comm (typeAExteriorHighestWeight k negativeLast i : ℂ)] at he
    exact he
  · intro i j hij
    apply smul_right_injective _ ha
    have he := hraise i j hij
    rw [hv, map_smul] at he
    simpa only [smul_zero] using he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The prescribed paired exterior vector has irreducible compact orbit.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_typeAExteriorOrbit_isotropicPairs_prescribedHighestWeight {l : ℕ}
    (hopp : Function.Involutive opp) (p : Fin l ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (horder : StrictAnti (h ∘ p)) (k : ℕ) (hk : k ≤ l) (negativeLast : Bool)
    (hε : (∃ x, opp x = x) → negativeLast = false)
    (b : Basis J ℂ (J → ℂ)) (e : 𝔨ℂ ≃ₗ⁅ℂ⁆ L) (hU : Module.Finite ℂ U[k])
    (hσ : IsSmoothFiniteRepresentation (I := I) hU (compactExteriorTensorRepresentation k)) :
    let B := Basis.tensorProduct (b.exteriorPower k) (b.exteriorPower k)
    let D := (complexifiedFiniteRepresentationLieHom hU _ hσ).comp e.symm.toLieHom
    let R := orthogonalPairingRootVector opp hopp
    (∀ i ST, D (R (p i) (p i)) (B ST) =
      (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • B ST) →
    (∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i)))) →
    ∃ (q : Fin k × Bool ↪ J) (c : Fin k → ℂ), (∀ i, c i * c i = -1) ∧
      let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
      let P := compactExteriorTensorOrbitSpan k x
      Representation.IsIrreducible (k := ℂ) (G := ↥K) (V := ↥P.toSubmodule) P.toRepresentation ∧
      (∀ i, D (R (p i) (p i)) x = (typeAExteriorHighestWeight k negativeLast i : ℂ) • x) ∧
      ∀ i j, h j < h i → D (R i j) x = 0 := by
  intro B D R hD hb
  obtain ⟨q, c, _, hc, _, hi, hw, hr⟩ :=
    exists_typeAExteriorOrbit_isotropicPairs_prescribedHighestWeight_with_support
      hopp p h hh hinj hpos hsurj horder k hk negativeLast hε b e hU hσ hD hb
  exact ⟨q, c, hc, hi, hw, hr⟩

end Langlands.RealCoveringGroups
