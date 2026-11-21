import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDExteriorHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorConsecutivePlaneProducts

/-! # The oriented Hodge sign of the middle exterior highest weight -/

noncomputable section

open Matrix Module Representation Set
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

set_option quotPrecheck false

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "P" => Fin r
local notation "a" => typeAConsecutivePairIndex (n := n)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "Iₒ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "E[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V" => (E[r] ⊗[ℂ] E[0])
local notation "E" => ExteriorAlgebra ℂ (J → ℂ)
local notation "b" => Pi.basisFun ℂ J
local notation "u" => fun i : P ↦ b (Fin.castSucc (a i))
local notation "v" => fun i : P ↦ b (Fin.succ (a i))
local notation "x" => fun i : P ↦ u i - Complex.I • v i
local notation "y" => fun i : P ↦ u i + Complex.I • v i

private local instance : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private theorem hodgePairing_consecutive :
    exteriorDot r (exteriorPower.ιMulti ℂ r y) (exteriorPower.ιMulti ℂ r x) = (2 : ℂ) ^ r := by
  rw [exteriorDot_wedge]
  have h (i j : P) : y j ⬝ᵥ x i = if i = j then 2 else 0 := by
    have h₁ : (a i).castSucc = (a j).castSucc ↔ i = j := by
      simp [Fin.ext_iff, typeAConsecutivePairIndex]
    have h₂ : (a i).succ = (a j).succ ↔ i = j := by
      simp [Fin.ext_iff, typeAConsecutivePairIndex]
    have h₃ : (a i).castSucc ≠ (a j).succ := by
      intro H
      have H' := congrArg Fin.val H
      change 2 * i.val = 2 * j.val + 1 at H'
      omega
    have h₄ : (a i).succ ≠ (a j).castSucc := Ne.symm (by
      intro H
      have H' := congrArg Fin.val H
      change 2 * j.val = 2 * i.val + 1 at H'
      omega)
    by_cases H : i = j
    · subst j
      norm_num [sub_eq_add_neg, Pi.basisFun_apply, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, single_one_dotProduct, Pi.single_apply, h₃, h₄, Complex.I_mul_I]
    · simp [sub_eq_add_neg, Pi.basisFun_apply, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, single_one_dotProduct, Pi.single_apply, H, h₁, h₂, h₃, h₄]
  rw [show (Matrix.of fun i j : P ↦ y j ⬝ᵥ x i) = Matrix.diagonal (fun _ : P ↦ (2 : ℂ)) from
    Matrix.ext fun i j ↦ by simpa [Matrix.diagonal_apply] using h i j, Matrix.det_diagonal]
  simp

private theorem exteriorVolume_ofFn :
    (Basis.ExteriorAlgebra b) Finset.univ =
      (List.ofFn (fun i : J ↦ ExteriorAlgebra.ι ℂ (b i))).prod := by
  have hm : (Finset.univ : Finset J).card = n + 1 := by simp
  rw [ExteriorAlgebra.basis_apply_ofCard b hm]
  let T := powersetCard.ofCard (s := (Finset.univ : Finset J)) hm
  let f : J → J := powersetCard.ofFinEmbEquiv.symm T
  have hf : id = f :=
    Finset.orderEmbOfFin_unique hm (fun _ ↦ Finset.mem_univ _) strictMono_id
  change ExteriorAlgebra.ιMulti ℂ (n + 1) (b ∘ f) = _
  rw [← hf, Function.comp_id, ExteriorAlgebra.ιMulti_apply]

private theorem wedgeTopCoordinate_consecutive (hm : 2 * r = n + 1) :
    wedgeTopCoordinate r (exteriorPower.ιMulti ℂ r x) (exteriorPower.ιMulti ℂ r y) =
      (-1 : ℂ)^(r).choose 2 * (2 * Complex.I)^r := by
  let A : J → E := fun j ↦ ExteriorAlgebra.ι ℂ (b j)
  let F : P → E × E := fun i ↦ (ExteriorAlgebra.ι ℂ (x i), ExteriorAlgebra.ι ℂ (y i))
  have hcomm : (List.ofFn F).Pairwise (fun z w ↦ w.1 * z.2 = -(z.2 * w.1)) := by
    apply List.pairwise_of_forall_mem_list
    intro z hz w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (x j) (y i))
  have h := listProduct_interleave_of_anticommute (R := ℂ) (List.ofFn F) hcomm
  simp only [List.map_ofFn, List.length_ofFn, Function.comp_def, F] at h
  have hpair (i : P) : ExteriorAlgebra.ι ℂ (x i) * ExteriorAlgebra.ι ℂ (y i) =
      (2 * Complex.I : ℂ) • (A ((a i).castSucc) * A ((a i).succ)) := by
    have hanti : ExteriorAlgebra.ι ℂ (v i) * ExteriorAlgebra.ι ℂ (u i) =
        -(ExteriorAlgebra.ι ℂ (u i) * ExteriorAlgebra.ι ℂ (v i)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (v i) (u i))
    simp only [map_sub, map_add, map_smul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [hanti]
    simp only [A, ExteriorAlgebra.ι_sq_zero, zero_add, smul_zero, add_zero, smul_neg,
      sub_neg_eq_add, sub_zero]
    rw [← add_smul, ← two_mul]
  have hscale (z : ℂ) (l : List E) : (l.map (z • ·)).prod = z ^ l.length • l.prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, smul_mul_smul_comm, smul_smul, pow_succ, mul_comm z]
  have hscale_ofFn (z : ℂ) (f : P → E) :
      (List.ofFn fun i ↦ z • f i).prod = z ^ r • (List.ofFn f).prod := by
    simpa only [List.map_ofFn, List.length_ofFn, Function.comp_def] using hscale z (List.ofFn f)
  have huv : (List.ofFn (fun i : P ↦ A ((a i).castSucc) * A ((a i).succ))).prod =
      (List.ofFn A).prod := by
    let B (i : ℕ) : E := if hi : i < n + 1 then A ⟨i,hi⟩ else 1
    have h₁ (i : P) : A ((a i).castSucc) * A ((a i).succ) = B (2*i.val) * B (2*i.val+1) := by
      have hi := i.isLt
      simp only [B, dif_pos (by omega : 2*i.val < n+1), dif_pos (by omega : 2*i.val+1 < n+1)]
      rfl
    have h₂ (i : J) : A i = B i.val := by
      simp only [B, dif_pos i.isLt]
    calc
      _ = ((List.range r).map fun i ↦ B (2 * i) * B (2 * i + 1)).prod := by
        rw [funext h₁]
        exact congrArg List.prod (list_ofFn_val_eq_range_map (fun i ↦ B (2*i) * B (2*i+1)) r)
      _ = ((List.range (2 * r)).map B).prod := (orderedPairProduct B r).symm
      _ = _ := by
        rw [hm, funext h₂]
        exact congrArg List.prod (list_ofFn_val_eq_range_map B (n + 1)).symm
  change (Basis.ExteriorAlgebra b).coord Finset.univ
    (ExteriorAlgebra.ιMulti ℂ r x * ExteriorAlgebra.ιMulti ℂ r y) = _
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, h, funext hpair]
  rw [hscale_ofFn, huv, ← exteriorVolume_ofFn, smul_smul, map_smul, Basis.coord_apply,
    Basis.repr_self]
  simp

private theorem consecutivePlane_positiveEigenvector
    (e : (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J) (i : P)
    (h₀ : e (.inl 0) = (a i).castSucc) (h₁ : e (.inl 1) = (a i).succ) (t : ℝ) :
    compactExteriorPowerRepresentation (ι := J) r (typeACompactPlaneRotation e t)
      (exteriorPower.ιMulti ℂ r x) =
        ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) • exteriorPower.ιMulti ℂ r x := by
  let A := ((typeACompactPlaneRotation e t).val.map (algebraMap ℝ ℂ)).toLin'
  let ζ : ℂ := (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)
  have hcol (k : J) (j : J) :
      A (b k) j = ((typeACompactPlaneRotation e t).val j k : ℂ) := by
    simp only [A, Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, Matrix.map_apply] <;> rfl
  have h00 : A (u i) = (Real.cos t : ℂ) • u i - (Real.sin t : ℂ) • v i := by
    ext j
    obtain ⟨j, rfl⟩ := e.surjective j
    change A (b ((a i).castSucc)) (e j) = _
    rw [hcol]
    rcases j with j | j
    · fin_cases j <;> simp [← h₀, ← h₁, typeACompactPlaneRotation_matrix,
        Matrix.submatrix_apply, sl2Rotation, Pi.basisFun_apply, Pi.single_apply]
    · simp [← h₀, ← h₁, typeACompactPlaneRotation_matrix,
        Matrix.submatrix_apply, Pi.basisFun_apply, Pi.single_apply]
  have h11 : A (v i) = (Real.sin t : ℂ) • u i + (Real.cos t : ℂ) • v i := by
    ext j
    obtain ⟨j, rfl⟩ := e.surjective j
    change A (b ((a i).succ)) (e j) = _
    rw [hcol]
    rcases j with j | j
    · fin_cases j <;> simp [← h₀, ← h₁, typeACompactPlaneRotation_matrix,
        Matrix.submatrix_apply, sl2Rotation, Pi.basisFun_apply, Pi.single_apply]
    · simp [← h₀, ← h₁, typeACompactPlaneRotation_matrix,
        Matrix.submatrix_apply, Pi.basisFun_apply, Pi.single_apply]
  have hfix (k : J) (hk₀ : k ≠ e (.inl 0)) (hk₁ : k ≠ e (.inl 1)) : A (b k) = b k := by
    obtain ⟨j, rfl⟩ := e.surjective k
    rcases j with j | j
    · fin_cases j
      · exact (hk₀ rfl).elim
      · exact (hk₁ rfl).elim
    · ext k
      obtain ⟨k, rfl⟩ := e.surjective k
      rw [hcol]
      rcases k with k | k
      · simp [typeACompactPlaneRotation_matrix, Matrix.submatrix_apply, Pi.basisFun_apply]
      · by_cases h : k = j <;>
          simp [typeACompactPlaneRotation_matrix, Matrix.submatrix_apply, Pi.basisFun_apply,
            Pi.single_apply, Matrix.one_apply, h]
  have hx (j : P) : A (x j) = (if j = i then ζ else 1) • x j := by
    by_cases h : j = i
    · subst j
      simp only [if_true, if_pos rfl, map_sub, map_smul, h00, h11, ζ, smul_add, smul_sub, add_smul,
        sub_smul, smul_smul]
      rw [show ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) * Complex.I =
          Complex.I * (Real.cos t : ℂ) + (Real.sin t : ℂ) by
        linear_combination -(Real.sin t : ℂ) * Complex.I_mul_I]
      module
    · have hb (c d : Bool) : (if c then (a j).succ else (a j).castSucc) ≠
          (if d then (a i).succ else (a i).castSucc) := by
        intro he
        have he' := congrArg Fin.val he
        have hj : j.val ≠ i.val := fun hval ↦ h (Fin.ext hval)
        cases c <;> cases d <;> simp [typeAConsecutivePairIndex] at he' <;> omega
      simp only [if_neg h, map_sub, map_smul, one_smul]
      rw [hfix _ (by simpa [h₀] using hb false false) (by simpa [h₁] using hb false true),
        hfix _ (by simpa [h₀] using hb true false) (by simpa [h₁] using hb true true)]
  change exteriorPower.map r A (exteriorPower.ιMulti ℂ r x) = _
  rw [exteriorPower.map_apply_ιMulti]
  change exteriorPower.ιMulti ℂ r (fun j ↦ A (x j)) = _
  rw [funext hx, AlternatingMap.map_smul_univ]
  have hprod : (∏ j : P, if j = i then ζ else 1) = ζ := by
    classical
    simpa only [if_pos rfl, if_true] using
      (Finset.prod_eq_single i (fun j _ hj ↦ if_neg hj) (by simp) :
        (∏ j : P, if j = i then ζ else 1) = if i = i then ζ else 1)
  rw [hprod]

private theorem middleConsecutive_positivePhase
    (hm : 2 * r = n + 1) (H : E[r] →ₗ[ℂ] E[r])
    (hH : H = orthogonalHodgeOperator (ι := J) r)
    (phase : ℂ) (hphase : H (exteriorPower.ιMulti ℂ r x) = phase • exteriorPower.ιMulti ℂ r x) :
    phase = typeDExteriorSpinHodgePhase r := by
  subst H
  have h := exteriorDot_hodge (exteriorPower.ιMulti ℂ r x) (exteriorPower.ιMulti ℂ r y)
  rw [hphase, map_smul, hodgePairing_consecutive, wedgeTopCoordinate_consecutive hm] at h
  change phase * (2 : ℂ)^r = _ at h
  apply mul_right_cancel₀ (pow_ne_zero r (by norm_num : (2 : ℂ) ≠ 0))
  rw [h, typeDExteriorSpinHodgePhase, mul_pow]
  ring

set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The Hodge eigenvalue on the positive middle exterior highest
weight is the phase determined by the ordered coordinate planes. -/
theorem orthogonalExterior_middleHighestWeight_positivePhase
    (hm : 2 * r = n + 1)
    (e : P → (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J)
    (he : ∀ i, e i (.inl 0) = (a i).castSucc ∧ e i (.inl 1) = (a i).succ)
    (w : V) (c : ℂ) :
    let ρ := matrixExteriorTensorOfDegrees (typeDExteriorCoordinateAction n)
      (typeDExteriorCoordinateAction n) r 0
    let T (i : P) := imaginaryFiniteRepresentationDifferential (I := Iₒ) inferInstance ρ
      (typeDExterior_smooth_with_degree_zero (n := n) r)
      (rootCompactGenerator (I := Iₒ) (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i)))
    let H := TensorProduct.map (orthogonalHodgeOperator (ι := J) r) (LinearMap.id : E[0] →ₗ[ℂ] E[0])
    (∀ w', (∀ i, T i w' = w') → w' ∈ ℂ ∙ w) →
    H w = c • w → c = typeDExteriorSpinHodgePhase r := by
  intro ρ T H hline hHw
  let q := compactExteriorTrivialFactorEquiv (n := n) r
  let X := exteriorPower.ιMulti ℂ r x
  let X₀ := q.symm X
  have hw (i : P) (t : ℝ) :
      ρ (typeACompactPlaneRotation (e i) t) X₀ =
        ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) • X₀ := by
    apply q.injective
    have hq := DFunLike.congr_fun (q.isIntertwining' (typeACompactPlaneRotation (e i) t)) X₀
    change q (ρ (typeACompactPlaneRotation (e i) t) X₀) =
      compactExteriorPowerRepresentation r (typeACompactPlaneRotation (e i) t) (q X₀) at hq
    change q (ρ (typeACompactPlaneRotation (e i) t) X₀) =
      q (((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) • X₀)
    rw [hq, map_smul, show q X₀ = X from q.apply_symm_apply X]
    exact consecutivePlane_positiveEigenvector (e i) i (he i).1 (he i).2 t
  let F := (Module.finBasis ℂ V).equivFun
  have hζ : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) (-Complex.I) 0 := by
    have hcos := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (Real.hasDerivAt_cos 0)
    have hsin := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (Real.hasDerivAt_sin 0)
    convert hcos.sub (hsin.const_mul Complex.I) using 1 <;>
      first | rfl | simp [Function.comp_def, Pi.sub_def]
  have hTv (i : P) : T i X₀ = X₀ := by
    let g := typeACompactPlaneRotation (e i)
    have hu := orbit_hasDerivAt_zero inferInstance ρ (typeDExterior_smooth_with_degree_zero (n := n) r)
      F g (contMDiff_typeACompactPlaneRotation_cayley (e i)) (typeACompactPlaneRotation_zero (e i)) X₀
    have hfun : (fun t ↦ F (ρ (g t) X₀)) =
        (fun t : ℝ ↦ ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) • F X₀) := by
      funext t
      rw [hw, map_smul]
    rw [hfun] at hu
    have hder := F.injective ((hu.unique (hζ.smul_const (F X₀))).trans (map_smul F _ _).symm)
    change Complex.I • finiteOrbitDerivative inferInstance ρ X₀
      (rootCompactGenerator g (typeACompactPlaneRotation_zero (e i))) = X₀
    rw [hder, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hline X₀ hTv)
  have hX : H X₀ = c • X₀ := by rw [← hs, map_smul, hHw, smul_smul, mul_comm s, ← smul_smul]
  apply middleConsecutive_positivePhase hm _ rfl c
  have Hq := congrArg q hX
  rw [compactExteriorTrivialFactorEquiv_hodge, map_smul] at Hq
  change orthogonalHodgeOperator r (q X₀) = c • q X₀ at Hq
  rw [show q X₀ = X from q.apply_symm_apply X] at Hq
  exact Hq

set_option Elab.async false in
set_option maxHeartbeats 1500000 in
/-- The middle exterior lines of highest weights $(1,\ldots,1)$
and $(1,\ldots,-1)$ lie in the eigenspaces with the positive and
negative oriented Hodge phases, respectively. -/
theorem exists_orthogonalExterior_middleHighestWeight_exactPhase
    (hm : 2 * r = n + 1) :
    let ρ := matrixExteriorTensorOfDegrees (typeDExteriorCoordinateAction n)
      (typeDExteriorCoordinateAction n) r 0
    ∃ (opp : J → J) (ho : Function.Involutive opp) (p : P ↪ J) (h : J → ℝ)
      (φ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₒ SO) ≃ₗ⁅ℂ⁆
        skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (e : P → (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J),
      (∀ i, e i (.inl 0) = (a i).castSucc ∧ e i (.inl 1) = (a i).succ) ∧
      StrictAnti (h ∘ p) ∧ (∀ j, h (opp j) = -h j) ∧ Function.Injective h ∧
      (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₒ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      let D := (complexifiedFiniteRepresentationLieHom inferInstance ρ
        (typeDExterior_smooth_with_degree_zero (n := n) r)).comp φ.symm.toLieHom
      ∀ negativeLast : Bool, ∃ w : V, w ≠ 0 ∧
        (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) w =
          (orthogonalExteriorHighestWeight r negativeLast i : ℂ) • w) ∧
        (∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) w = 0) ∧
        TensorProduct.map (orthogonalHodgeOperator (ι := J) r) LinearMap.id w =
          (if negativeLast then -typeDExteriorSpinHodgePhase r else typeDExteriorSpinHodgePhase r) • w := by
  intro ρ
  obtain ⟨opp, ho, p, h, φ, e, he, hanti, hh, hinj, hφ, H⟩ :=
    exists_orthogonalExterior_prescribed_highestWeight_line (n := n) r le_rfl
  refine ⟨opp, ho, p, h, φ, e, he, hanti, hh, hinj, hφ, ?_⟩
  intro D neg
  have hno : 2 * r + 1 = n + 1 → neg = false := by intro h; omega
  obtain ⟨wp, hp, hpwt, hpline, hpraise, hph⟩ := H false (fun _ ↦ rfl)
  have hmid : r + r = Fintype.card J := by rw [Fintype.card_fin]; omega
  obtain ⟨cp, _, hcp⟩ := hph hmid
  have hOne (i : P) : orthogonalExteriorHighestWeight r false i = 1 := by
    simp [orthogonalExteriorHighestWeight, typeAExteriorHighestWeight, i.isLt]
  have hTf (i : P) (w : V) : imaginaryFiniteRepresentationDifferential (I := Iₒ)
      inferInstance ρ (typeDExterior_smooth_with_degree_zero (n := n) r)
      (rootCompactGenerator (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) w =
      D (orthogonalPairingRootVector opp ho (p i) (p i)) w := by
    dsimp only [D]
    rw [← hφ i, LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply]
    rfl
  have hcp' := orthogonalExterior_middleHighestWeight_positivePhase hm e he wp cp
    (fun w hw ↦ hpline w (fun i ↦ by
      change D (orthogonalPairingRootVector opp ho (p i) (p i)) w = _
      rw [hOne, Int.cast_one, one_smul]
      exact (hTf i w).symm.trans (hw i)))
    hcp
  cases neg
  · exact ⟨wp,hp,hpwt,hpraise,by simpa only [Bool.false_eq_true, if_false, hcp'] using hcp⟩
  · obtain ⟨wn, hn, hnwt, hnline, hnraise, hnh⟩ := H true hno
    obtain ⟨cn, _, hcn⟩ := hnh hmid
    have heq := orthogonalExterior_middle_highestWeight_hodge_sign r hmid e he wp wn hp cp cn
      (fun i ↦ (hTf i wp).trans (hpwt i))
      (fun w hw ↦ hnline w (fun i ↦ (hTf i w).symm.trans (hw i))) hcp hcn
    exact ⟨wn,hn,hnwt,hnraise,by simpa only [if_true, ← hcp', ← heq] using hcn⟩

end Langlands.RealCoveringGroups
