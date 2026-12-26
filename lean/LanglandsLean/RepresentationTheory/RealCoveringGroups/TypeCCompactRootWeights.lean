import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCExteriorTensorWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticStandardRootExponentials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation

/-! # Exterior weights of the standard compact symplectic root rotations -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix Module Representation Set
open scoped BigOperators ContDiff Manifold TensorProduct

attribute [local instance] complexModuleReal complexModuleScalarTower

variable {ι : Type} {α E H : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

local notation "Sp" => (Matrix.symplecticGroup ι ℝ : Type _)
local notation "A" => symplecticDiagonalMatrixSubgroup ι
local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "W[" k "]" => (⋀[ℂ]^k (ι → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])

variable [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [CompactSpace ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

attribute [local instance] TensorProduct.instModule
local instance typeCTensorAddCommGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ
set_option quotPrecheck false in
local notation "T[" k "]" => (signedSubsetRepresentation (ι := ι) k).comp
  (typeCCompactWeylEquiv (ι := ι)).toMonoidHom

omit [LinearOrder ι] [LieGroup I ∞ ↥KC] [CompactSpace ↥KC] [T2Space ↥KC] in
/-- Smooth real entries give smooth entries of the complex defining action. -/
theorem contMDiff_symplecticOrthogonalComplexMatrix_entry
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val i j)) (i j : ι) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : KC ↦ symplecticOrthogonalComplexMatrix g i j) := by
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact contDiff_mul.contMDiff⟩
  simp_rw [symplecticOrthogonalComplexMatrix_entry]
  exact (Complex.ofRealCLM.contMDiff.comp (hEntry (.inl i) (.inl j))).add
    (contMDiff_const.mul (Complex.ofRealCLM.contMDiff.comp (hEntry (.inr i) (.inl j))))

omit [LinearOrder ι] [TopologicalSpace ↥KC] [CompactSpace ↥KC] [T2Space ↥KC] in
/-- The defining action of the compact symplectic coordinate rotation has
weight one on the selected line and weight zero on every other line.

Blueprint: unitary_shimura.type_c_spherical_petite_realization
-/
theorem typeCCoordinateRotation_weights (p : ι) (t : ℝ) (i : ι) :
    let a : ι → ℝ := Pi.single p t
    let g : KC := ⟨symplecticCoordinateRotations (Multiplicative.ofAdd a),
      symplecticCoordinateRotations_mem_orthogonal a⟩
    (symplecticOrthogonalComplexMatrix g).toLin' (Pi.basisFun ℂ ι i) =
      Complex.exp ((((if i = p then (1 : ℤ) else 0) : ℤ) : ℂ) *
        Complex.I * (t : ℂ)) • Pi.basisFun ℂ ι i := by
  intro a g
  change (symplecticOrthogonalComplexMatrix ⟨_, symplecticCoordinateRotations_mem_orthogonal a⟩).toLin'
    (Pi.basisFun ℂ ι i) = _
  rw [symplecticOrthogonalComplexMatrix_coordinateRotations]
  funext j
  rw [Matrix.diagonal_toLin']
  have h (j : ι) : (Real.cos (a j) : ℂ) + Complex.I * (Real.sin (a j) : ℂ) =
      Complex.exp ((a j : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [mul_comm]
  rw [Pi.smul_apply, smul_eq_mul]
  change ((Real.cos (a j) : ℂ) + Complex.I * (Real.sin (a j) : ℂ)) *
    Pi.basisFun ℂ ι i j = _
  rw [h j]
  by_cases hij : j = i
  · subst j
    by_cases hip : i = p <;> simp [a, hip, Pi.basisFun_apply, mul_comm]
  · simp [Pi.basisFun_apply, hij]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The signed subset Weyl class is realized by a petite compact type
when the prescribed smooth compact rotations have the indicated exterior
weights and the coordinate matrix entries are smooth.

Blueprint: unitary_shimura.type_c_spherical_petite_realization
-/
theorem signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents
    (k : ℕ) (hk : k ≤ Fintype.card ι)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val i j))
    (γ : α → ℝ → KC) (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h0 : ∀ a, γ a 0 = 1)
    (hweight : ∀ a, ∃ (e : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ),
      (∀ t i, (symplecticOrthogonalComplexMatrix (γ a t)).toLin' (e i) =
        Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • e i) ∧
      ∀ S : powersetCard ι k,
        let w := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
        (-1 : ℤ) ≤ w ∧ w ≤ 1) :
    ∃ hT : IsIrreducible T[k], weylTypeMk A KC (FDRep.of T[k]) hT ∈
      petiteWeylConstituents A KC (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a))
        (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) := by
  let : Finite ↥(A ⊓ KC) := finite_typeCCompactCartanIntersection
  let r := symplecticOrthogonalComplexMatrix (ι := ι)
  let q := typeCCompactWeylEquiv (ι := ι)
  have hT : IsIrreducible T[k] := (irreducible_comp_surjective_iff q.toMonoidHom q.surjective _).mpr
    (signedSubsetRepresentation_irreducible k hk)
  refine ⟨hT, ?_⟩
  let hV : Module.Finite ℂ V[k] := Module.Finite.of_basis
    (Basis.tensorProduct ((Pi.basisFun ℂ ι).exteriorPower k) ((Pi.basisFun ℂ ι).exteriorPower k))
  have hC := contMDiff_symplecticOrthogonalComplexMatrix_entry hEntry
  have hsm := isSmoothFiniteRepresentation_matrixExteriorTensor (I := I) r k hV hC
  have hlevel := hasRepresentationLevelAtMost_matrixExteriorTensor_of_weights (I := I)
    r k hV hsm γ hs h0 hweight
  exact weylTypeMk_mem_sphericalPetiteWeylConstituents_of_level A KC
    (symplecticCompactExteriorTensorRepresentation (ι := ι) k) hV hsm _ hlevel _ hT
    (typeCCompactExteriorTensorSphericalEquiv (ι := ι) k)

end

open Matrix Module Set
open scoped BigOperators ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct

variable {ι : Type} {β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "SMat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "root" => symplecticMatrixRootVector

set_option maxHeartbeats 1000000 in
private theorem symplecticBlockPlaneRotation_complexMatrix (e : Fin 2 ⊕ β ≃ ι) (t : ℝ)
    (g : KC) (hg : g.val = symplecticBlockInclusion e (symplecticPlaneRotation t)) :
    symplecticOrthogonalComplexMatrix g =
      (typeACompactPlaneRotation e t).val.map (algebraMap ℝ ℂ) := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [symplecticOrthogonalComplexMatrix_entry, hg, typeACompactPlaneRotation_matrix]
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  let f := symplecticBlockInclusion e (symplecticPlaneRotation t)
  have hf := symplecticBlockInclusion_apply_index e (symplecticPlaneRotation t)
  have h₁ (i j : Fin 2) :
      f.val (.inl (e (.inl i))) (.inl (e (.inl j))) = (sl2Rotation t).val i j :=
    hf (.inl (.inl i)) (.inl (.inl j))
  have h₂ (i j : Fin 2) :
      f.val (.inr (e (.inl i))) (.inl (e (.inl j))) = 0 :=
    hf (.inl (.inr i)) (.inl (.inl j))
  have h₃ (i : Fin 2) (j : β) :
      f.val (.inl (e (.inl i))) (.inl (e (.inr j))) = 0 :=
    hf (.inl (.inl i)) (.inr (.inl j))
  have h₄ (i : Fin 2) (j : β) :
      f.val (.inr (e (.inl i))) (.inl (e (.inr j))) = 0 :=
    hf (.inl (.inr i)) (.inr (.inl j))
  have h₅ (i : β) (j : Fin 2) :
      f.val (.inl (e (.inr i))) (.inl (e (.inl j))) = 0 :=
    hf (.inr (.inl i)) (.inl (.inl j))
  have h₆ (i : β) (j : Fin 2) :
      f.val (.inr (e (.inr i))) (.inl (e (.inl j))) = 0 :=
    hf (.inr (.inr i)) (.inl (.inl j))
  have h₇ (i j : β) :
      f.val (.inl (e (.inr i))) (.inl (e (.inr j))) = (1 : Matrix β β ℝ) i j := by
    have h := hf (.inr (.inl i)) (.inr (.inl j))
    change f.val (.inl (e (.inr i))) (.inl (e (.inr j))) =
      (1 : Matrix (β ⊕ β) (β ⊕ β) ℝ) (.inl i) (.inl j) at h
    simpa only [Matrix.one_apply, Sum.inl.injEq] using h
  have h₈ (i j : β) :
      f.val (.inr (e (.inr i))) (.inl (e (.inr j))) = 0 := by
    have h := hf (.inr (.inr i)) (.inr (.inl j))
    change f.val (.inr (e (.inr i))) (.inl (e (.inr j))) =
      (1 : Matrix (β ⊕ β) (β ⊕ β) ℝ) (.inr i) (.inl j) at h
    simpa only [Matrix.one_apply, reduceCtorEq, if_false] using h
  change (f.val (.inl (e i)) (.inl (e j)) : ℂ) +
      Complex.I * (f.val (.inr (e i)) (.inl (e j)) : ℂ) = _
  rcases i with i | i <;> rcases j with j | j
  · simp [h₁, h₂]
  · simp [h₃, h₄]
  · simp [h₅, h₆]
  · simp [h₇, h₈]

/-- The defining complex action of the compact difference-root rotation
has weights \(1,-1\) on the corresponding plane and zero on its complement.

Blueprint: unitary_shimura.type_c_compact_root_weights
-/
theorem typeCDifferenceRotation_weights (e : Fin 2 ⊕ β ≃ ι) (γ : ℝ → KC)
    (hγ : ∀ t, (γ t).val = symplecticBlockInclusion e (symplecticPlaneRotation t)) :
    ∃ b : Basis ι ℂ (ι → ℂ), ∀ t i,
      (symplecticOrthogonalComplexMatrix (γ t)).toLin' (b i) =
        Complex.exp (((((if i = e (.inl 0) then (1 : ℤ) else 0) -
          (if i = e (.inl 1) then 1 else 0)) : ℤ) : ℂ) *
          Complex.I * (t : ℂ)) • b i := by
  obtain ⟨b, hb⟩ := typeACompactPlaneRotation_coordinate_weights e
  exact ⟨b, fun t i ↦ by
    rw [symplecticBlockPlaneRotation_complexMatrix e t (γ t) (hγ t)]
    exact hb t i⟩

/-- The sum-root rotation has the same weights as the difference-root
rotation, since the two are conjugate by a compact coordinate phase.

Blueprint: unitary_shimura.type_c_compact_root_weights
-/
theorem typeCSumRotation_weights (e : Fin 2 ⊕ β ≃ ι) (γ : ℝ → KC)
    (hγ : ∀ t, (γ t).val = symplecticBlockInclusion e (symplecticPlaneRotationPlus t)) :
    ∃ b : Basis ι ℂ (ι → ℂ), ∀ t i,
      (symplecticOrthogonalComplexMatrix (γ t)).toLin' (b i) =
        Complex.exp ((((if i = e (.inl 0) then (1 : ℤ) else 0) -
          (if i = e (.inl 1) then 1 else 0) : ℤ) : ℂ) *
          Complex.I * (t : ℂ)) • b i := by
  let a : Fin 2 → ℝ := ![Real.pi / 2, 0]
  let f := symplecticBlockInclusion e
  let v := symplecticCoordinateRotations (Multiplicative.ofAdd a)
  let z : ι → ℝ := Sum.elim a (fun _ : β ↦ 0) ∘ e.symm
  let u : KC := ⟨symplecticCoordinateRotations (Multiplicative.ofAdd z),
    symplecticCoordinateRotations_mem_orthogonal z⟩
  have hu : u.val = f v := (symplecticBlockInclusion_coordinateRotations e a).symm
  let η (t : ℝ) : KC := u⁻¹ * γ t * u
  have hη (t : ℝ) : (η t).val = f (symplecticPlaneRotation t) := by
    change u.val⁻¹ * (γ t).val * u.val = _
    rw [hγ t, hu]
    change (f v)⁻¹ * f (v * symplecticPlaneRotation t * v⁻¹) * f v = _
    simp [map_mul, mul_assoc]
  obtain ⟨b, hb⟩ := typeCDifferenceRotation_weights e η hη
  let Q : KC →* Module.End ℂ (ι → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ)).toMonoidHom.comp
      symplecticOrthogonalComplexMatrix
  let F := LinearEquiv.ofBijective (Q u)
    ((Module.End.isUnit_iff (Q u)).mp ((Group.isUnit u).map Q))
  refine ⟨b.map F, fun t i ↦ ?_⟩
  have hmul : γ t * u = u * η t := by simp [η, mul_assoc]
  have he := congrArg (fun g : KC ↦ Q g (b i)) hmul
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at he
  change Q (γ t) (F (b i)) = _ • F (b i)
  change Q (γ t) (F (b i)) = F (Q (η t) (b i)) at he
  rw [he, show Q (η t) (b i) = _ from hb t i, map_smul]

private theorem typeCRotationWeight_reverse (γ : ℝ → KC)
    (b : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ)
    (h : ∀ t i, (symplecticOrthogonalComplexMatrix (γ t)).toLin' (b i) =
      Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • b i) :
    ∀ t i, (symplecticOrthogonalComplexMatrix (γ (-t))).toLin' (b i) =
      Complex.exp (((-m i : ℤ) : ℂ) * Complex.I * (t : ℂ)) • b i := by
  intro t i
  simpa only [Complex.ofReal_neg, Int.cast_neg, neg_mul, mul_neg] using h (-t) i

variable [LinearOrder ι]

set_option quotPrecheck false in
local notation "ExteriorWeights(" j "," γ ")" =>
  ∃ (b : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ),
    (∀ t i, (symplecticOrthogonalComplexMatrix (γ t)).toLin' (b i) =
      Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • b i) ∧
    ∀ S : powersetCard ι j,
      let w := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
      (-1 : ℤ) ≤ w ∧ w ≤ 1

private theorem exteriorWeights_reverse (j : ℕ) (γ : ℝ → KC)
    (h : ExteriorWeights(j, γ)) : ExteriorWeights(j, fun t ↦ γ (-t)) := by
  obtain ⟨b, m, hb, hm⟩ := h
  refine ⟨b, -m, typeCRotationWeight_reverse γ b m hb, fun S ↦ ?_⟩
  have hS := hm S
  dsimp only at hS ⊢
  simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  exact ⟨by linarith [hS.2], by linarith [hS.1]⟩

private theorem typeCDifferenceRotation_exteriorWeights (j : ℕ) (i l : ι) (hil : i ≠ l)
    (γ : ℝ → KC) (hγ : ∀ t, (γ t).val.val =
      NormedSpace.exp (t • (root (.inl i) (.inl l) - root (.inl l) (.inl i)))) :
    ExteriorWeights(j, γ) := by
  let e := symplecticPairEquiv i l hil
  have he (t : ℝ) : (γ t).val = symplecticBlockInclusion e (symplecticPlaneRotation t) := by
    apply Subtype.ext
    rw [hγ t]
    simpa [e] using (symplecticPlaneRotation_eq_exp e t).symm
  obtain ⟨b, hb⟩ := typeCDifferenceRotation_weights e γ he
  refine ⟨b, (fun a ↦ (if a = i then (1 : ℤ) else 0) - (if a = l then 1 else 0)),
    ?_, subset_planeWeight_bounds i l⟩
  intro t a
  have h := hb t a
  simp only [e, symplecticPairEquiv_zero, symplecticPairEquiv_one] at h
  by_cases ha : a = i <;> by_cases hb' : a = l <;> simp only [ha, hb', if_true, if_false] at h ⊢ <;> exact h

private theorem typeCSumRotation_exteriorWeights (j : ℕ) (i l : ι) (hil : i ≠ l)
    (γ : ℝ → KC) (hγ : ∀ t, (γ t).val.val =
      NormedSpace.exp (t • (root (.inr i) (.inl l) - root (.inl l) (.inr i)))) :
    ExteriorWeights(j, γ) := by
  let e := symplecticPairEquiv i l hil
  have he (t : ℝ) : (γ t).val = symplecticBlockInclusion e (symplecticPlaneRotationPlus t) := by
    apply Subtype.ext
    rw [hγ t]
    simpa [e] using (symplecticPlaneRotationPlus_eq_exp e t).symm
  obtain ⟨b, hb⟩ := typeCSumRotation_weights e γ he
  refine ⟨b, (fun a ↦ (if a = i then (1 : ℤ) else 0) - (if a = l then 1 else 0)),
    ?_, subset_planeWeight_bounds i l⟩
  intro t a
  have h := hb t a
  simp only [e, symplecticPairEquiv_zero, symplecticPairEquiv_one] at h
  by_cases ha : a = i <;> by_cases hb' : a = l <;> simp only [ha, hb', if_true, if_false] at h ⊢ <;> exact h

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem typeCLongRotation_exteriorWeights (j : ℕ) (i : ι)
    (γ : ℝ → KC) (hγ : ∀ t, (γ t).val.val =
      NormedSpace.exp (t • (root (.inl i) (.inr i) - root (.inr i) (.inl i)))) :
    ExteriorWeights(j, γ) := by
  let η (t : ℝ) : KC :=
    ⟨symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single i t)),
      symplecticCoordinateRotations_mem_orthogonal _⟩
  have he : γ = fun t ↦ η (-t) := by
    funext t
    apply Subtype.ext
    apply Subtype.ext
    rw [hγ t]
    exact (symplecticCoordinateRotation_single_eq_exp i t).symm
  have hη : ExteriorWeights(j, η) := by
    refine ⟨Pi.basisFun ℂ ι, (fun a ↦ if a = i then (1 : ℤ) else 0), ?_,
      subset_singleWeight_bounds i⟩
    intro t a
    have h := typeCCoordinateRotation_weights i t a
    dsimp only at h
    by_cases ha : a = i <;> simp only [ha, if_true, if_false] at h ⊢ <;> exact h
  exact he.symm ▸ exteriorWeights_reverse j η hη

set_option maxHeartbeats 1700000 in
/-- The exterior weights of the exponential of the difference of opposite
standard symplectic root vectors belong to \([-1,1]\).

Blueprint: unitary_shimura.type_c_compact_root_weights
-/
theorem typeCStandardRootRotation_exteriorWeights (j : ℕ) (p q : ι ⊕ ι) (hpq : p ≠ q)
    (γ : ℝ → KC) (hγ : ∀ t, (γ t).val.val =
      NormedSpace.exp (t • (root p q - root q p))) :
    ExteriorWeights(j, γ) := by
  have hrev (t : ℝ) : (γ (-t)).val.val =
      NormedSpace.exp (t • (root q p - root p q)) := by
    rw [hγ, neg_smul, ← smul_neg, neg_sub]
  rcases p with i | i <;> rcases q with l | l
  · exact typeCDifferenceRotation_exteriorWeights j i l
      (fun h ↦ hpq (congrArg Sum.inl h)) γ hγ
  · by_cases h : i = l
    · subst l
      exact typeCLongRotation_exteriorWeights j i γ hγ
    · have hw := exteriorWeights_reverse j (fun t ↦ γ (-t))
        (typeCSumRotation_exteriorWeights j l i (Ne.symm h) _ hrev)
      simpa only [neg_neg] using hw
  · by_cases h : i = l
    · subst l
      have hw := exteriorWeights_reverse j (fun t ↦ γ (-t))
        (typeCLongRotation_exteriorWeights j i _ hrev)
      simpa only [neg_neg] using hw
    · exact typeCSumRotation_exteriorWeights j i l h γ hγ
  · have he (x y : ι) : root (.inr x) (.inr y) = -root (.inl y) (.inl x) := by
      ext (k | k) (l | l) <;> simp [symplecticMatrixRootVector]
    apply typeCDifferenceRotation_exteriorWeights j i l
      (fun h ↦ hpq (congrArg Sum.inr h)) γ
    intro t
    rw [hγ, he i l, he l i, neg_sub_neg]

omit [LinearOrder ι] in
/-- A compact exponential with reciprocal opposite-root coefficients has
coefficient one or minus one.

Blueprint: unitary_shimura.type_c_compact_root_weights
-/
theorem symplecticCompactRoot_coefficient (p q : ι ⊕ ι) (hpq : p ≠ q)
    (γ : ℝ → KC) (c : ℝ) (hc : c ≠ 0)
    (hγ : ∀ t, (γ t).val.val = NormedSpace.exp (t • (c • root p q - c⁻¹ • root q p))) :
    c = 1 ∨ c = -1 := by
  let : CompleteSpace SMat := FiniteDimensional.complete ℝ SMat
  let X : SMat := c • root p q - c⁻¹ • root q p
  let T : SMat →L[ℝ] SMat :=
    (Matrix.transposeLinearEquiv (ι ⊕ ι) (ι ⊕ ι) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have h := hasDerivAt_exp_smul_const X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have ht := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have he : (fun t : ℝ ↦ (NormedSpace.exp (t • X))ᵀ * NormedSpace.exp (t • X)) =
      (fun _ : ℝ ↦ (1 : SMat)) := by
    funext t
    have ho := (Matrix.mem_orthogonalGroup_iff' (A := (γ t).val.val)).mp (γ t).property
    simpa only [hγ t, X] using ho
  have hd := (ht.mul h).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq he.symm)
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (1 : SMat))
  have hs : Xᵀ + X = 0 := by
    simp only [Function.comp_apply, zero_smul, NormedSpace.exp_zero, mul_one] at h0
    change Xᵀ + (1 : SMat)ᵀ * X = 0 at h0
    simpa only [Matrix.transpose_one, one_mul] using h0
  have hopp : root q p p q = 0 := by
    rcases p with i | i <;> rcases q with j | j
    · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inl h)
      simp [symplecticMatrixRootVector, hij, Ne.symm hij]
    · simp [symplecticMatrixRootVector]
    · simp [symplecticMatrixRootVector]
    · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inr h)
      simp [symplecticMatrixRootVector, hij, Ne.symm hij]
  have hentry := congrArg (fun A : SMat ↦ A p q) hs
  simp only [X, Matrix.transpose_sub, Matrix.transpose_smul,
    symplecticMatrixRootVector_transpose, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, hopp, symplecticMatrixRootVector_apply,
    mul_zero, mul_one, Matrix.zero_apply, sub_zero, zero_sub] at hentry
  have hcinv : c = c⁻¹ := by linarith
  exact mul_self_eq_one_iff.mp ((congrArg (fun x : ℝ ↦ c * x) hcinv).trans (mul_inv_cancel₀ hc))

/-- The exterior weight bound also holds for a normalized opposite pair
with reciprocal coefficients, provided its exponential is compact.

Blueprint: unitary_shimura.type_c_compact_root_weights
-/
theorem typeCCompactRootRotation_exteriorWeights (j : ℕ) (p q : ι ⊕ ι) (hpq : p ≠ q)
    (γ : ℝ → KC) (c : ℝ) (hc : c ≠ 0)
    (hγ : ∀ t, (γ t).val.val = NormedSpace.exp (t • (c • root p q - c⁻¹ • root q p))) :
    ExteriorWeights(j, γ) := by
  rcases symplecticCompactRoot_coefficient p q hpq γ c hc hγ with rfl | rfl
  · apply typeCStandardRootRotation_exteriorWeights j p q hpq γ
    intro t
    simpa only [inv_one, one_smul] using hγ t
  · apply typeCStandardRootRotation_exteriorWeights j q p (Ne.symm hpq) γ
    intro t
    simpa only [inv_neg, inv_one, neg_smul, one_smul, neg_sub_neg] using hγ t

section Realization

variable {κ E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The signed subset classes occur in the spherical petite Weyl set for
smooth compact rotations given by normalized symplectic root exponentials.

Blueprint: unitary_shimura.type_c_compact_root_weights
-/
theorem signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents_of_normalizedRootExponentials
    {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] [LinearOrder ι₀]
    [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι₀)]
    [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι₀)]
    [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι₀)]
    [CompactSpace ↥(symplecticOrthogonalSubgroup ι₀)] [T2Space ↥(symplecticOrthogonalSubgroup ι₀)]
    (j : ℕ) (hj : j ≤ Fintype.card ι₀)
    (hEntry : ∀ i l, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun g : symplecticOrthogonalSubgroup ι₀ ↦ g.val.val i l))
    (p q : κ → ι₀ ⊕ ι₀) (hpq : ∀ a, p a ≠ q a)
    (γ : κ → ℝ → symplecticOrthogonalSubgroup ι₀)
    (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a)) (h0 : ∀ a, γ a 0 = 1)
    (c : κ → ℝ) (hc : ∀ a, c a ≠ 0)
    (hγ : ∀ a t, (γ a t).val.val =
      NormedSpace.exp (t • (c a • root (p a) (q a) - (c a)⁻¹ • root (q a) (p a)))) :
    let A := symplecticDiagonalMatrixSubgroup ι₀
    let K := symplecticOrthogonalSubgroup ι₀
    let T := (signedSubsetRepresentation (ι := ι₀) j).comp
      (typeCCompactWeylEquiv (ι := ι₀)).toMonoidHom
    ∃ hT : Representation.IsIrreducible T, weylTypeMk A K (FDRep.of T) hT ∈
      petiteWeylConstituents A K (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a))
        (Representation.trivial ℂ ↥(A ⊓ K) ℂ) (trivial_comp_cartan_inclusion A K) :=
  signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents j hj hEntry γ hs h0
    (fun a ↦ typeCCompactRootRotation_exteriorWeights j (p a) (q a) (hpq a) (γ a)
      (c a) (hc a) (hγ a))

end Realization

end Langlands.RealCoveringGroups
