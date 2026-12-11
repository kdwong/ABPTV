import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyHighestWeightOrbits
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalHodgeOperator
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSmooth

/-! # Prescribed orthogonal exterior highest weights in arbitrary coordinates -/

noncomputable section

open Matrix Module Representation Set LieAlgebra LieAlgebra.Orthogonal
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {X : Type} [Fintype X] [LinearOrder X]
local notation "J" => Fin (n+1)
local notation "P" => Fin ((n+1)/2)
local notation "a" => typeAConsecutivePairIndex (n := n)
local notation "SO" => (Matrix.specialOrthogonalGroup X ℝ : Type)
local notation "S" => (LieAlgebra.Orthogonal.so X ℝ).toSubmodule
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "𝔨" => GroupLieAlgebra Iₛ SO
local notation "E[" k "]" => (⋀[ℂ]^k (X → ℂ))
local notation "V[" k "]" => (E[k] ⊗[ℂ] E[0])

local instance orthogonalPrescribedExteriorAddCommGroup (k : ℕ) : AddCommGroup V[k] := Module.addCommMonoidToAddCommGroup ℂ
local instance orthogonalPrescribedExteriorRealModule (k : ℕ) : Module ℝ V[k] := Module.restrictScalars ℝ ℂ _
local instance orthogonalPrescribedExteriorScalarTower (k : ℕ) : IsScalarTower ℝ ℂ V[k] := IsScalarTower.restrictScalars ℝ ℂ _

/-- The dominant weight in exterior degree `k`, allowing both signs of
the last coordinate in even middle degree. -/
def orthogonalExteriorHighestWeight {l : ℕ} (k : ℕ) (negativeLast : Bool) (i : Fin l) : ℤ :=
  typeAExteriorHighestWeight k negativeLast i / 2

private theorem orthogonalExteriorHighestWeight_properties {l k : ℕ} (hk : k ≤ l)
    (negativeLast : Bool) :
    let m := orthogonalExteriorHighestWeight (l := l) k negativeLast
    (∀ i, |m i| ≤ 1) ∧
      (∀ i j, i < j → |m j| ≤ m i) ∧
      (negativeLast = false → ∀ i, 0 ≤ m i) ∧
      k = (Finset.univ.filter fun i ↦ m i ≠ 0).card := by
  intro m
  have hformula (i : Fin l) : m i =
      if i.val < k then if negativeLast = true ∧ i.val + 1 = l then -1 else 1 else 0 := by
    dsimp only [m, orthogonalExteriorHighestWeight, typeAExteriorHighestWeight]
    split_ifs <;> norm_num
  have habs (i : Fin l) : |m i| = if i.val < k then 1 else 0 := by
    rw [hformula]
    split_ifs <;> norm_num
  refine ⟨fun i ↦ by rw [habs]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · intro i j hij
    have h : i.val + 1 ≠ l := by have := j.isLt; change i.val < j.val at hij; omega
    rw [habs, hformula]
    simp only [h, and_false, if_false]
    have hij' : i.val < j.val := hij
    split_ifs <;> omega
  · intro h i
    rw [hformula]
    simp only [h, Bool.false_eq_true, false_and, if_false]
    split_ifs <;> norm_num
  · have he : (Finset.univ.filter fun i ↦ m i ≠ 0) =
        Finset.univ.filter fun i : Fin l ↦ i.val < k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hformula]
      split_ifs <;> simp_all
    rw [he, Fin.card_filter_val_lt, Nat.min_eq_right hk]

private def coordinateAction :
    Matrix.specialOrthogonalGroup X ℝ →* Matrix X X ℂ :=
  (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp (Matrix.specialOrthogonalGroup _ ℝ).subtype

local notation "ρ[" k "]" => matrixExteriorTensorOfDegrees (coordinateAction (X := X))
  (coordinateAction (X := X)) k 0

private theorem smooth_exterior_with_degree_zero (k : ℕ) :
    IsSmoothFiniteRepresentation (I := Iₛ) inferInstance ρ[k] := by
  have he (i j : X) : ContMDiff Iₛ 𝓘(ℝ, ℂ) ∞
      (fun g : SO ↦ coordinateAction g i j) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_specialOrthogonalCayley_entry i j)
  exact isSmoothFiniteRepresentation_tprod_matrixExteriorPowers _ _ k 0 inferInstance he he

/-- An orthogonal diagonal sign change intertwines the middle Hodge operator
with the corresponding determinant sign. -/
theorem orthogonalHodgeOperator_exteriorPower_signDiagonal_reindex (k : ℕ)
    (hk : k+k = Fintype.card X) (d : X → ℤˣ) :
    let R := exteriorPower.map k (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin'
    (orthogonalHodgeOperator (ι := X) k).comp R = subsetSign d Finset.univ • R.comp (orthogonalHodgeOperator (ι := X) k) := by
  intro R
  apply (((Pi.basisFun ℂ X).exteriorPower k)).ext
  intro S₀
  let T := powersetCard.compl hk S₀
  have hR (A : powersetCard X k) : R (((Pi.basisFun ℂ X).exteriorPower k) A) = subsetSign d A.val • ((Pi.basisFun ℂ X).exteriorPower k) A :=
    exteriorPower_diagonal_basis k _ A
  have hT : subsetSign d T.val = subsetSign d Finset.univ * subsetSign d S₀.val := by
    change subsetSign d S₀.valᶜ = _
    convert subsetSign_compl_eq_total_mul d S₀.val using 2 <;> ext i <;> simp
  have hsign : subsetSign d Finset.univ * subsetSign d Finset.univ = 1 := by
    unfold subsetSign
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rcases Int.units_eq_one_or (d i) with he | he <;> norm_num [he]
  change (orthogonalHodgeOperator (ι := X) k) (R (((Pi.basisFun ℂ X).exteriorPower k) S₀)) = subsetSign d Finset.univ • R ((orthogonalHodgeOperator (ι := X) k) (((Pi.basisFun ℂ X).exteriorPower k) S₀))
  rw [hR S₀, map_smul, orthogonalHodgeOperator_basis hk, map_smul, hR T,
    hT, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [show subsetSign d Finset.univ *
      orthogonalHodgeSign hk S₀ * (subsetSign d Finset.univ * subsetSign d S₀.val) =
    (subsetSign d Finset.univ * subsetSign d Finset.univ) *
      (subsetSign d S₀.val * orthogonalHodgeSign hk S₀) by ring, hsign, one_mul]

/-- Diagonal signs preserve or reverse a compact plane rotation according
    to the product of their signs on its two coordinates. -/
theorem typeACompactPlaneRotation_mul_signDiagonal
    {Y U : Type*} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    (e : Fin 2 ⊕ U ≃ Y) (d : Y → ℤˣ) (t : ℝ) :
    let s : ℝ := ((d (e (.inl 0)) : ℤ) : ℝ) * ((d (e (.inl 1)) : ℤ) : ℝ)
    let R := Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℝ))
    R * (typeACompactPlaneRotation e t).val =
      (typeACompactPlaneRotation e (s*t)).val * R := by
  intro s R
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [R, Matrix.diagonal_mul, Matrix.mul_diagonal, typeACompactPlaneRotation_matrix,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · rcases Int.units_eq_one_or (d (e (.inl 0))) with h₀ | h₀ <;>
      rcases Int.units_eq_one_or (d (e (.inl 1))) with h₁ | h₁ <;>
      fin_cases i <;> fin_cases j <;>
      simp [s, h₀, h₁, sl2Rotation, Real.cos_neg, Real.sin_neg]
  · simp
  · simp
  · by_cases h : i = j
    · subst j
      simp
    · simp [h]

set_option maxHeartbeats 900000 in
private theorem exteriorPlaneRotation_signDiagonal (k : ℕ)
    (e : Fin 2 ⊕ Fin (Fintype.card X - 2) ≃ X) (d : X → ℤˣ) (t : ℝ) :
    let s : ℝ := ((d (e (.inl 0)) : ℤ) : ℝ) * ((d (e (.inl 1)) : ℤ) : ℝ)
    let R := TensorProduct.map
      (exteriorPower.map k (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin')
      (LinearMap.id : E[0] →ₗ[ℂ] E[0])
    R.comp (ρ[k] (typeACompactPlaneRotation e t)) =
      (ρ[k] (typeACompactPlaneRotation e (s*t))).comp R := by
  intro s R
  let Δ := Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))
  let A₁ := (coordinateAction (X := X)) (typeACompactPlaneRotation e t)
  let Y := (coordinateAction (X := X)) (typeACompactPlaneRotation e (s*t))
  have h : Δ * A₁ = Y * Δ := by
    let Δ₀ := Matrix.diagonal (fun i : X ↦ ((d i : ℤ) : ℝ))
    have hΔ : (algebraMap ℝ ℂ).mapMatrix Δ₀ = Δ := by
      ext i j
      change algebraMap ℝ ℂ (Δ₀ i j) = Δ i j
      by_cases h : i = j <;> simp [Δ₀, Δ, h]
    have he := congrArg ((algebraMap ℝ ℂ).mapMatrix)
      (typeACompactPlaneRotation_mul_signDiagonal e d t)
    change (algebraMap ℝ ℂ).mapMatrix (Δ₀ * (typeACompactPlaneRotation e t).val) =
      (algebraMap ℝ ℂ).mapMatrix ((typeACompactPlaneRotation e (s*t)).val * Δ₀) at he
    rw [map_mul, map_mul, hΔ] at he
    exact he
  have hXY : Δ.toLin'.comp A₁.toLin' = Y.toLin'.comp Δ.toLin' := by
    simpa only [Matrix.toLin'_mul] using congrArg Matrix.toLin' h
  have hzero (C : Matrix X X ℂ) (y : E[0]) : exteriorPower.map 0 C.toLin' y = y := by
    apply (exteriorPower.zeroEquiv ℂ (X → ℂ)).injective
    exact LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality C.toLin') y
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, R, TensorProduct.map_tmul, LinearMap.id_apply,
    matrixExteriorTensorOfDegrees, Representation.tprod_apply,
    matrixExteriorPowerRepresentation]
  change
    exteriorPower.map k Δ.toLin' (exteriorPower.map k A₁.toLin' x) ⊗ₜ[ℂ]
      exteriorPower.map 0 A₁.toLin' y =
    exteriorPower.map k Y.toLin' (exteriorPower.map k Δ.toLin' x) ⊗ₜ[ℂ]
      exteriorPower.map 0 Y.toLin' y
  simp only [hzero]
  have hmap := congrArg (exteriorPower.map k) hXY
  rw [exteriorPower.map_comp, exteriorPower.map_comp] at hmap
  exact congrArg (fun u ↦ u ⊗ₜ[ℂ] y) (LinearMap.congr_fun hmap x)

set_option maxHeartbeats 1650000 in
/-- The asserted exterior highest weight occurs on a unique weight line.
The second tensor factor is the trivial exterior power of degree zero. -/
theorem exists_orthogonalExterior_prescribed_highestWeight_line_reindex
    (f : J ≃ X) (k : ℕ) (hk : k ≤ (n+1)/2) :
    ∃ (opp : X → X) (ho : Function.Involutive opp) (p : P ↪ X) (h : X → ℝ)
      (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (e : P → (Fin 2 ⊕ Fin (Fintype.card X - 2)) ≃ X),
      (∀ i, e i (.inl 0) = f (a i).castSucc ∧ e i (.inl 1) = f (a i).succ) ∧
      StrictAnti (h ∘ p) ∧ (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧
      (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      let D := (complexifiedFiniteRepresentationLieHom inferInstance ρ[k]
        (smooth_exterior_with_degree_zero k)).comp φ.symm.toLieHom
      ∀ negativeLast : Bool, (2 * ((n+1)/2) + 1 = n+1 → negativeLast = false) →
        let w := orthogonalExteriorHighestWeight k negativeLast
        ∃ v : V[k], v ≠ 0 ∧
          (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) v = (w i : ℂ) • v) ∧
          (∀ u, (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) u = (w i : ℂ) • u) →
            u ∈ ℂ ∙ v) ∧
          (∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) v = 0) ∧
          (k+k = Fintype.card X → ∃ c : ℂ, c*c = (-1 : ℂ)^k ∧
            TensorProduct.map (orthogonalHodgeOperator (ι := X) k) LinearMap.id v = c • v) := by
  classical
  obtain ⟨opp, ho, p, h, F, b, hpair, hfix, hh, hinj, hpos, hsurj, hanti, hF, hb, heig⟩ :=
    exists_typeA_consecutivePairing_height_comparison (n := n)
  let opp' := f ∘ opp ∘ f.symm
  have ho' : Function.Involutive opp' := by
    intro x
    simp only [opp', Function.comp_apply, Equiv.symm_apply_apply, ho _, Equiv.apply_symm_apply]
  let p' := p.trans f.toEmbedding
  let h' := h ∘ f.symm
  obtain ⟨F', b', hF', hb', heig'⟩ :=
    exists_orthogonalPairedPlanes_reindex f opp ho p F hF b hb heig
  have hpair' (i : P) : opp' (p' i) = f (a i).castSucc ∧ p' i = f (a i).succ := by
    change f (opp (f.symm (f (p i)))) = _ ∧ f (p i) = _
    rw [Equiv.symm_apply_apply, (hpair i).1, (hpair i).2]
    exact ⟨rfl, rfl⟩
  have hh' (x : X) : h' (opp' x) = -h' x := by
    simp only [h', opp', Function.comp_apply, Equiv.symm_apply_apply, hh]
  have hpos' (i : P) : 0 < h' (p' i) := by
    simpa [h', p'] using hpos i
  have hsurj' (x : X) (hx : 0 < h' x) : ∃ i, p' i = x := by
    obtain ⟨i, hi⟩ := hsurj (f.symm x) hx
    exact ⟨i, (congrArg f hi).trans (f.apply_symm_apply x)⟩
  have hanti' : StrictAnti (h' ∘ p') := by
    simpa [h', p', Function.comp_def] using hanti
  have hne (i : P) : opp' (p' i) ≠ p' i := by
    rw [(hpair' i).1, (hpair' i).2]
    intro he
    have hd := congrArg Fin.val (f.injective he)
    change (a i).val = (a i).val + 1 at hd
    omega
  choose e he₀ he₁ using fun i ↦ exists_typeA_planeIndexEquiv (opp' (p' i)) (p' i) (hne i)
  obtain ⟨C, _, hφ, hrot⟩ :=
    exists_specialOrthogonalCayleyPairedRotations_with_matrix opp' ho' p' e he₀ he₁ F' hF' b' heig'
  let φ := C.trans F'
  let D := (complexifiedFiniteRepresentationLieHom inferInstance ρ[k]
    (smooth_exterior_with_degree_zero k)).comp φ.symm.toLieHom
  let B := Basis.tensorProduct (b'.exteriorPower k) (b'.exteriorPower 0)
  refine ⟨opp', ho', p', h', φ, e, fun i ↦ ⟨(he₀ i).trans (hpair' i).1,
    (he₁ i).trans (hpair' i).2⟩, hanti', hh', (hinj.comp f.symm.injective), hφ, ?_⟩
  intro D' negativeLast hε
  let w := orthogonalExteriorHighestWeight (l := (n+1)/2) k negativeLast
  obtain ⟨hb, hd, hnonneg, hcard⟩ := orthogonalExteriorHighestWeight_properties hk negativeLast
  have hd' (i j : P) (hij : h' (p' j) < h' (p' i)) : |w j| ≤ w i :=
    hd i j (lt_of_not_ge (fun hji ↦ (not_le_of_gt hij) (hanti'.antitone hji)))
  have hbound (i : P) : |w i| ≤ 2 := (hb i).trans (by norm_num)
  have hzero : 0 = (Finset.univ.filter fun i ↦ |w i| = 2).card := by
    rw [show (Finset.univ.filter fun i ↦ |w i| = 2) = ∅ by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact ne_of_lt ((hb i).trans_lt (by norm_num))]
    rfl
  have hD (i : P) (ST : powersetCard X k × powersetCard X 0) :
      D (orthogonalPairingRootVector opp' ho' (p' i) (p' i)) (B ST) =
        (orthogonalExteriorPairWeight p' (opp' ∘ p') ST.1.val ST.2.val i : ℂ) • B ST := by
    change complexifiedFiniteRepresentationLieHom _ _ _ (φ.symm _) (B ST) = _
    rw [← hφ i, φ.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul]
    change imaginaryFiniteRepresentationDifferential _ _ _ _ (B ST) = _
    exact imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_pairedBasis
      ((coordinateAction (X := X))) k 0 inferInstance (smooth_exterior_with_degree_zero k)
      (typeACompactPlaneRotation (e i)) (contMDiff_typeACompactPlaneRotation_cayley (e i))
      (typeACompactPlaneRotation_zero (e i)) b' p' (opp' ∘ p') i (hrot i) ST
  obtain ⟨ST, hv, hw, hline, hraise⟩ :=
    exists_orthogonalExterior_highestWeight_line ho' p' h' hh' (hinj.comp f.symm.injective) hpos' hsurj' w hbound hd'
      (fun x hx ↦ hnonneg (hε (hfix ⟨f.symm x, f.injective (hx.trans (f.apply_symm_apply x).symm)⟩))) k 0 hcard hzero B D hD
  refine ⟨B ST, hv, hw, hline, hraise, ?_⟩
  intro hmid
  let H := orthogonalHodgeOperator (ι := X) k
  let u := B ST
  let A : IntertwiningMap ρ[k] ρ[k] :=
    ⟨TensorProduct.map H LinearMap.id, fun g ↦ by
      apply TensorProduct.ext'
      intro x y
      let z := matrixExteriorPowerRepresentation ((coordinateAction (X := X))) 0 g y
      change H (compactExteriorPowerRepresentation k g x) ⊗ₜ[ℂ] z =
        compactExteriorPowerRepresentation k g (H x) ⊗ₜ[ℂ] z
      exact congrArg (fun w ↦ w ⊗ₜ[ℂ] z) (orthogonalHodgeOperator_intertwines hmid g x)⟩
  have hA (X : ℂ ⊗[ℝ] 𝔨) (v : V[k]) :
      A (complexifiedFiniteRepresentationLieHom inferInstance ρ[k]
        (smooth_exterior_with_degree_zero k) X v) =
      complexifiedFiniteRepresentationLieHom inferInstance ρ[k]
        (smooth_exterior_with_degree_zero k) X (A v) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul c X =>
      simp only [complexifiedFiniteRepresentationLieHom_apply,
        complexifiedFiniteRepresentationDifferential_tmul, LinearMap.smul_apply, map_smul]
      exact congrArg (c • ·) (finiteRepresentationDifferential_natural_of_intertwining
        inferInstance inferInstance ρ[k] ρ[k] (smooth_exterior_with_degree_zero k)
        (smooth_exterior_with_degree_zero k) A.toLinearMap (A.isIntertwining _ _) X v)
    | add X Y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have hAu : A u ∈ ℂ ∙ u := hline _ (fun i ↦ by
    have hh'' := hA (φ.symm (orthogonalPairingRootVector opp' ho' (p' i) (p' i))) u
    change A (D _ u) = D _ (A u) at hh''
    rw [hw i, map_smul] at hh''
    exact hh''.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hAu
  have hA₂ (v : V[k]) : A (A v) = (-1 : ℂ)^k • v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul x y =>
      change H (H x) ⊗ₜ[ℂ] y = _
      rw [orthogonalHodgeOperator_sq hmid, TensorProduct.smul_tmul']
  have he : (c*c) • u = (-1 : ℂ)^k • u := by
    have hs := hA₂ u
    rw [← hc, map_smul, ← hc, smul_smul] at hs
    exact hs
  exact ⟨c, smul_left_injective ℂ hv he, hc.symm⟩

set_option maxHeartbeats 2000000 in
/-- The Hodge eigenvalues on the two prescribed middle highest-weight lines
are opposite. The rotation on each consecutive plane fixes the orientation
used to assign the last highest-weight coordinate. -/
theorem orthogonalExterior_middle_highestWeight_hodge_sign_reindex
    (f : J ≃ X) (k : ℕ) (hmid : k+k = Fintype.card X)
    (e : P → (Fin 2 ⊕ Fin (Fintype.card X - 2)) ≃ X)
    (he : ∀ i, e i (.inl 0) = f (a i).castSucc ∧ e i (.inl 1) = f (a i).succ)
    (vPos vNeg : V[k]) (hvPos : vPos ≠ 0) (cPos cNeg : ℂ) :
    let T (i : P) := imaginaryFiniteRepresentationDifferential (I := Iₛ)
      inferInstance ρ[k] (smooth_exterior_with_degree_zero k)
      (rootCompactGenerator (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i)))
    let H := TensorProduct.map (orthogonalHodgeOperator (ι := X) k)
      (LinearMap.id : E[0] →ₗ[ℂ] E[0])
    (∀ i, T i vPos = (orthogonalExteriorHighestWeight k false i : ℂ) • vPos) →
    (∀ u, (∀ i, T i u = (orthogonalExteriorHighestWeight k true i : ℂ) • u) → u ∈ ℂ ∙ vNeg) →
    H vPos = cPos • vPos → H vNeg = cNeg • vNeg → cNeg = -cPos := by
  classical
  intro T H hv hline hPos hNeg
  have hk : 2*k = n+1 := by
    rw [← Fintype.card_congr f, Fintype.card_fin] at hmid
    omega
  have hk₀ : 0 < k := by omega
  let j : P := ⟨k-1, by omega⟩
  let j₀ := f (a j).castSucc
  let d (i : X) : ℤˣ := if i = j₀ then -1 else 1
  let A := Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))
  let R₀ := exteriorPower.map k A.toLin'
  let R := TensorProduct.map R₀ (LinearMap.id : E[0] →ₗ[ℂ] E[0])
  have hsign : subsetSign d Finset.univ = -1 := by
    simp [subsetSign, d, apply_ite]
  have hR : H.comp R = -R.comp H := by
    have h := orthogonalHodgeOperator_exteriorPower_signDiagonal_reindex k hmid d
    change (orthogonalHodgeOperator k).comp R₀ =
      subsetSign d Finset.univ • R₀.comp (orthogonalHodgeOperator k) at h
    rw [hsign] at h
    apply TensorProduct.ext'
    intro x y
    have h' := LinearMap.congr_fun h x
    change orthogonalHodgeOperator k (R₀ x) =
      (-1 : ℂ) • R₀ (orthogonalHodgeOperator k x) at h'
    change (orthogonalHodgeOperator k (R₀ x)) ⊗ₜ[ℂ] y =
      -(R₀ (orthogonalHodgeOperator k x) ⊗ₜ[ℂ] y)
    rw [h']
    change ((-1 : ℂ) • R₀ (orthogonalHodgeOperator k x)) ⊗ₜ[ℂ] y =
      (-R₀ (orthogonalHodgeOperator k x)) ⊗ₜ[ℂ] y
    exact congrArg (fun z : E[k] ↦ z ⊗ₜ[ℂ] y)
      (neg_one_smul ℂ (R₀ (orthogonalHodgeOperator k x)))
  have hAA : A * A = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases Int.units_eq_one_or (d i) with h | h <;> norm_num [h]
  have hR₀ : R₀.comp R₀ = LinearMap.id := by
    rw [show R₀ = exteriorPower.map k A.toLin' from rfl, ← exteriorPower.map_comp,
      ← Matrix.toLin'_mul, hAA, Matrix.toLin'_one, exteriorPower.map_id]
  have hRR : R.comp R = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    change R₀ (R₀ x) ⊗ₜ[ℂ] y = x ⊗ₜ[ℂ] y
    exact congrArg (fun u ↦ u ⊗ₜ[ℂ] y) (LinearMap.congr_fun hR₀ x)
  have hRv : R vPos ≠ 0 := by
    intro hz
    have h := LinearMap.congr_fun hRR vPos
    change R (R vPos) = vPos at h
    rw [hz, map_zero] at h
    exact hvPos h.symm
  let s (i : P) : ℝ := if i = j then -1 else 1
  have hs (i : P) :
      ((d (e i (.inl 0)) : ℤ) : ℝ) * ((d (e i (.inl 1)) : ℤ) : ℝ) = s i := by
    rw [(he i).1, (he i).2]
    have h₂ : f (a i).succ ≠ j₀ := by
      intro h
      have he := congrArg Fin.val (f.injective h)
      change 2 * i.val + 1 = 2 * j.val at he
      omega
    have h₁ : f (a i).castSucc = j₀ ↔ i = j := by
      refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ congrArg (fun i : P ↦ f (a i).castSucc) h⟩
      have hv := congrArg Fin.val (f.injective h)
      change 2 * i.val = 2 * j.val at hv
      omega
    simp only [d, h₁, if_neg h₂, s]
    split_ifs <;> norm_num
  have hcoef (i : P) :
      (orthogonalExteriorHighestWeight k true i : ℂ) =
        (s i : ℂ) * (orthogonalExteriorHighestWeight k false i : ℂ) := by
    have hpos : i.val < k := by have := i.isLt; omega
    have heq : i.val + 1 = (n+1)/2 ↔ i = j := by
      refine ⟨fun h ↦ Fin.ext (by change i.val = k-1; omega), ?_⟩
      rintro rfl
      change k-1 + 1 = (n+1)/2
      omega
    simp only [orthogonalExteriorHighestWeight, typeAExteriorHighestWeight, if_pos hpos,
      heq, true_and, Bool.false_eq_true, false_and, if_false, s]
    split_ifs <;> norm_num
  have hmem : R vPos ∈ ℂ ∙ vNeg := hline _ (fun i ↦ by
    let γ := typeACompactPlaneRotation (e i)
    let η := fun t : ℝ ↦ γ (s i * t)
    have hγ := contMDiff_typeACompactPlaneRotation_cayley (e i)
    have hγ₀ := typeACompactPlaneRotation_zero (e i)
    have hη : ContMDiff 𝓘(ℝ, ℝ) Iₛ ∞ η := hγ.comp (contMDiff_const.mul contMDiff_id)
    have hη₀ : η 0 = 1 := by
      change γ (s i * 0) = 1
      rwa [mul_zero]
    have he (t : ℝ) (v : V[k]) : R (ρ[k] (γ t) v) = ρ[k] (η t) (R v) := by
      have h := exteriorPlaneRotation_signDiagonal k (e i) d t
      dsimp only at h
      rw [hs i] at h
      exact LinearMap.congr_fun h v
    have hdiff := imaginaryFiniteRepresentationDifferential_intertwines_of_curves
      inferInstance inferInstance ρ[k] ρ[k] (smooth_exterior_with_degree_zero k)
      (smooth_exterior_with_degree_zero k) γ η hγ hη hγ₀ hη₀ R he vPos
    change R (T i vPos) = _ at hdiff
    rw [hv i, map_smul] at hdiff
    rw [hcoef]
    by_cases hj : i = j
    · have hη' : η = fun t ↦ γ (-t) := funext (fun t ↦ by simp [η, s, hj])
      have hZ : rootCompactGenerator (I := Iₛ) η hη₀ =
          -rootCompactGenerator (I := Iₛ) γ hγ₀ := by
        have hz := rootCompactGenerator_reverse γ hγ hγ₀
        simpa only [rootCompactGenerator_eq_mfderiv, hη'] using hz
      rw [hZ, imaginaryFiniteRepresentationDifferential_neg, LinearMap.neg_apply] at hdiff
      simpa only [s, if_pos hj, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
        neg_smul, neg_neg] using congrArg Neg.neg hdiff.symm
    · have hη' : η = γ := funext (fun t ↦ by simp [η, s, hj])
      have hZ : rootCompactGenerator (I := Iₛ) η hη₀ =
          rootCompactGenerator (I := Iₛ) γ hγ₀ := by
        simp only [rootCompactGenerator_eq_mfderiv, hη']
      rw [hZ] at hdiff
      simpa only [s, if_neg hj, Complex.ofReal_one, one_mul] using hdiff.symm)
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hmem
  have he₁ : H (R vPos) = cNeg • R vPos := by rw [← hz, map_smul, hNeg, smul_comm z cNeg]
  have he₂ : H (R vPos) = (-cPos) • R vPos := by
    have h := LinearMap.congr_fun hR vPos
    change H (R vPos) = -R (H vPos) at h
    rwa [hPos, map_smul, ← neg_smul] at h
  exact smul_left_injective ℂ hRv (he₁.symm.trans he₂)


set_option maxHeartbeats 1600000 in
/-- The positive and negative middle highest weights occur in the Hodge
eigenspaces with the same phase and opposite signs. -/
theorem exists_orthogonalExterior_middle_highestWeight_hodge_reindex
    (f : J ≃ X) (k : ℕ) (hmid : k+k = Fintype.card X) :
    ∃ (opp : X → X) (ho : Function.Involutive opp) (p : P ↪ X) (h : X → ℝ)
      (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (e : P → (Fin 2 ⊕ Fin (Fintype.card X - 2)) ≃ X) (c : ℂ),
      (∀ i, e i (.inl 0) = f (a i).castSucc ∧ e i (.inl 1) = f (a i).succ) ∧
      StrictAnti (h ∘ p) ∧ (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧
      (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      c*c = (-1 : ℂ)^k ∧
      let D := (complexifiedFiniteRepresentationLieHom inferInstance ρ[k]
        (smooth_exterior_with_degree_zero k)).comp φ.symm.toLieHom
      ∀ negativeLast : Bool, ∃ v : V[k], v ≠ 0 ∧
        (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) v =
          (orthogonalExteriorHighestWeight k negativeLast i : ℂ) • v) ∧
        (∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) v = 0) ∧
        TensorProduct.map (orthogonalHodgeOperator (ι := X) k) LinearMap.id v =
          (if negativeLast then -c else c) • v := by
  have hk : k+k = n+1 := by
    rw [← Fintype.card_congr f, Fintype.card_fin] at hmid
    exact hmid
  obtain ⟨opp, ho, p, h, φ, e, he, hanti, hh, hinj, hφ, hV⟩ :=
    exists_orthogonalExterior_prescribed_highestWeight_line_reindex f k (by omega)
  let D := (complexifiedFiniteRepresentationLieHom inferInstance ρ[k]
    (smooth_exterior_with_degree_zero k)).comp φ.symm.toLieHom
  let H := TensorProduct.map (orthogonalHodgeOperator (ι := X) k)
    (LinearMap.id : E[0] →ₗ[ℂ] E[0])
  obtain ⟨v₁, hn₁, hw₁, _, hr₁, h₁⟩ := hV false (fun _ ↦ rfl)
  obtain ⟨v₂, hn₂, hw₂, hl₂, hr₂, h₂⟩ := hV true (fun hl ↦ (by omega : False).elim)
  obtain ⟨c₁, hc₁, h₁⟩ := h₁ hmid
  obtain ⟨c₂, _, h₂⟩ := h₂ hmid
  have hD (i : P) : D (orthogonalPairingRootVector opp ho (p i) (p i)) =
      imaginaryFiniteRepresentationDifferential (I := Iₛ) inferInstance ρ[k]
        (smooth_exterior_with_degree_zero k)
        (rootCompactGenerator (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) := by
    rw [← hφ i]
    change complexifiedFiniteRepresentationLieHom _ _ _ (φ.symm (φ _)) = _
    rw [φ.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul]
    rfl
  have hw₁' (i : P) :
      imaginaryFiniteRepresentationDifferential (I := Iₛ) inferInstance ρ[k]
        (smooth_exterior_with_degree_zero k)
        (rootCompactGenerator (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i)))
        v₁ = (orthogonalExteriorHighestWeight k false i : ℂ) • v₁ :=
    (congrArg (fun f : Module.End ℂ V[k] ↦ f v₁) (hD i)).symm.trans (hw₁ i)
  have hl₂' (u : V[k]) (hu : ∀ i : P,
      imaginaryFiniteRepresentationDifferential (I := Iₛ) inferInstance ρ[k]
        (smooth_exterior_with_degree_zero k)
        (rootCompactGenerator (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i)))
        u = (orthogonalExteriorHighestWeight k true i : ℂ) • u) : u ∈ ℂ ∙ v₂ :=
    hl₂ u (fun i ↦ (congrArg (fun f : Module.End ℂ V[k] ↦ f u) (hD i)).trans (hu i))
  have hc := orthogonalExterior_middle_highestWeight_hodge_sign_reindex f k hmid e he v₁ v₂ hn₁ c₁ c₂
    hw₁' hl₂' h₁ h₂
  refine ⟨opp, ho, p, h, φ, e, c₁, he, hanti, hh, hinj, hφ, hc₁, ?_⟩
  intro D' s
  cases s
  · exact ⟨v₁, hn₁, hw₁, hr₁, h₁⟩
  · exact ⟨v₂, hn₂, hw₂, hr₂, hc ▸ h₂⟩



end Langlands.RealCoveringGroups
