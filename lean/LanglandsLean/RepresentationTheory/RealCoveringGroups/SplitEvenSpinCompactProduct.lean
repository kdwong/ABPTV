import LanglandsLean.RepresentationTheory.RealCoveringGroups.DefiniteSpinVectorCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalGraphCompactImage

/-! # The compact product in the split even Clifford realization -/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "Q₊" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (1 : ℝ))
local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Q" => QuadraticMap.weightedSumSquares ℝ
  (Sum.elim (fun _ : J ↦ (1 : ℝ)) (fun _ : J ↦ (-1 : ℝ)))
local notation "Mat" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "Block" => orthogonalProductBlockUnits (T := J) (J := J)
private def splitEvenSpinMatrixAction : spinGroup Q →* Matˣ :=
  MonoidHom.comp (Units.map LinearMap.toMatrixAlgEquiv'.toAlgHom.toMonoidHom) (spinVectorAction Q)

local notation "MatAction" => splitEvenSpinMatrixAction (J := J)

/-- Inclusion of the positive quadratic summand. -/
def splitEvenSpinPositiveInclusion : Q₊ →qᵢ Q where
  toFun v := Sum.elim v 0
  map_add' v w := by funext i; cases i <;> simp
  map_smul' c v := by funext i; cases i <;> simp
  map_app' v := by
    rw [signatureQuadric_apply]
    simp [QuadraticMap.weightedSumSquares_apply, pow_two]

/-- Inclusion of the negative quadratic summand. -/
def splitEvenSpinNegativeInclusion : Q₋ →qᵢ Q where
  toFun v := Sum.elim 0 v
  map_add' v w := by funext i; cases i <;> simp
  map_smul' c v := by funext i; cases i <;> simp
  map_app' v := by
    rw [signatureQuadric_apply]
    simp [QuadraticMap.weightedSumSquares_apply, pow_two]

private theorem splitEvenSpin_orthogonal
    (v w : J → ℝ) :
    (Q).IsOrtho (splitEvenSpinPositiveInclusion v) (splitEvenSpinNegativeInclusion w) := by
  rw [QuadraticMap.isOrtho_def]
  change Q (Sum.elim v (0 : J → ℝ) + Sum.elim (0 : J → ℝ) w) =
    Q (Sum.elim v (0 : J → ℝ)) + Q (Sum.elim (0 : J → ℝ) w)
  simp [signatureQuadric_apply, Pi.add_apply, sub_eq_add_neg]

/-- The product of the spin groups of the two definite summands,
viewed in the original split spin group. -/
def splitEvenSpinCompactProductHom : spinGroup Q₊ × spinGroup Q₋ →* spinGroup Q :=
  spinOrthogonalProductHom splitEvenSpinPositiveInclusion splitEvenSpinNegativeInclusion
    splitEvenSpin_orthogonal

/-- The compact subgroup in the Clifford realization is the inverse
image of the determinant-one orthogonal block product. -/
def splitEvenSpinBlockCompact : Subgroup (spinGroup Q) :=
  (Block).range.comap MatAction

private def splitEvenSpinBlockRangeEquiv : (SO × SO) ≃* (Block).range :=
  MulEquiv.ofBijective (Block).rangeRestrict
    ⟨fun x y h ↦ orthogonalProductBlockUnits_injective (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- The two definite matrix projections on the compact subgroup of the
split Clifford group. -/
def splitEvenSpinBlockProjection : splitEvenSpinBlockCompact (J := J) →* (SO × SO) :=
  (splitEvenSpinBlockRangeEquiv (J := J)).symm.toMonoidHom.comp
    (((MatAction).comp (splitEvenSpinBlockCompact (J := J)).subtype).codRestrict
      (Block).range (fun x ↦ x.property))

theorem splitEvenSpinBlockProjection_block (x : splitEvenSpinBlockCompact (J := J)) :
    Block (splitEvenSpinBlockProjection x) = MatAction x.val := by
  let a : (Block).range := ⟨MatAction x.val, x.property⟩
  exact congrArg (fun u : (Block).range ↦ u.val)
    ((splitEvenSpinBlockRangeEquiv (J := J)).apply_symm_apply a)

theorem finite_splitEvenSpinBlockProjection_ker [Nonempty J] :
    Finite (splitEvenSpinBlockProjection (J := J)).ker := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hQ : (Q).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
    apply bot_unique
    intro w hw
    rw [Submodule.mem_bot]
    funext i
    exact Pi.mem_spanSubset_iff.mp hw i (by cases i <;> norm_num)
  let F (x : (splitEvenSpinBlockProjection (J := J)).ker) : CliffordAlgebra Q := x.val.val.val
  have hf : Function.Injective F := fun x y h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))
  refine Finite.of_injective (fun x ↦ (⟨F x, ?_⟩ : ({1, -1} : Set (CliffordAlgebra Q))))
    (fun x y h ↦ hf (congrArg (fun u : ({1, -1} : Set (CliffordAlgebra Q)) ↦ u.val) h))
  have h := splitEvenSpinBlockProjection_block x.val
  rw [show splitEvenSpinBlockProjection x.val = 1 from x.property, map_one] at h
  have H : spinVectorAction Q x.val.val = 1 := by
    let L : Module.End ℝ (J ⊕ J → ℝ) ≃ₐ[ℝ] Mat := LinearMap.toMatrixAlgEquiv'
    have hm : L (spinVectorAction Q x.val.val : Module.End ℝ (J ⊕ J → ℝ)) = 1 :=
      congrArg Units.val h.symm
    apply Units.ext
    exact L.injective (hm.trans (map_one L).symm)
  change F x = 1 ∨ F x ∈ ({-1} : Set (CliffordAlgebra Q))
  exact coe_eq_one_or_neg_one_of_spinVectorAction_eq_one Q hQ x.val.val H

/-- The vector action of the two Clifford inclusions is the orthogonal
block product of the vector actions in the summands. -/
theorem splitEvenSpinMatrixAction_product
    (u : spinGroup Q₊) (v : spinGroup Q₋) :
    (MatAction (splitEvenSpinCompactProductHom (u, v)) : Mat) =
      Matrix.fromBlocks
        (LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₊ u : Module.End ℝ (J → ℝ))) 0 0
        (LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₋ v : Module.End ℝ (J → ℝ))) := by
  let f := splitEvenSpinPositiveInclusion (J := J)
  let g := splitEvenSpinNegativeInclusion (J := J)
  have hl (j : J) : f (Pi.single j 1) = Pi.single (.inl j) 1 := by
    change Sum.elim (Pi.single j 1) (0 : J → ℝ) = _
    funext k
    cases k <;> simp [Pi.single_apply]
  have hr (j : J) : g (Pi.single j 1) = Pi.single (.inr j) 1 := by
    change Sum.elim (0 : J → ℝ) (Pi.single j 1) = _
    funext k
    cases k <;> simp [Pi.single_apply]
  have hL (w : J → ℝ) :
      (spinVectorAction Q (splitEvenSpinCompactProductHom (u, v)) :
        Module.End ℝ (J ⊕ J → ℝ)) (f w) =
        f ((spinVectorAction Q₊ u : Module.End ℝ (J → ℝ)) w) := by
    change (spinVectorAction Q (spinMap f u * spinMap g v) :
      Module.End ℝ (J ⊕ J → ℝ)) (f w) = _
    rw [map_mul, Units.val_mul, Module.End.mul_apply,
      spinVectorAction_spinMap_eq_self_of_orthogonal g v (f w)
        (fun x ↦ (splitEvenSpin_orthogonal w x).symm),
      spinVectorAction_spinMap]
  have hR (w : J → ℝ) :
      (spinVectorAction Q (splitEvenSpinCompactProductHom (u, v)) :
        Module.End ℝ (J ⊕ J → ℝ)) (g w) =
        g ((spinVectorAction Q₋ v : Module.End ℝ (J → ℝ)) w) := by
    change (spinVectorAction Q (spinMap f u * spinMap g v) :
      Module.End ℝ (J ⊕ J → ℝ)) (g w) = _
    rw [map_mul, Units.val_mul, Module.End.mul_apply, spinVectorAction_spinMap,
      spinVectorAction_spinMap_eq_self_of_orthogonal f u _
        (fun x ↦ splitEvenSpin_orthogonal x _)]
  change LinearMap.toMatrixAlgEquiv'
    (spinVectorAction Q (splitEvenSpinCompactProductHom (u, v)) : Module.End ℝ (J ⊕ J → ℝ)) = _
  ext (i | i) (j | j)
  · rw [LinearMap.toMatrixAlgEquiv'_apply, ← hl j]
    exact congrFun (hL (Pi.single j 1)) (Sum.inl i)
  · rw [LinearMap.toMatrixAlgEquiv'_apply, ← hr j]
    exact congrFun (hR (Pi.single j 1)) (Sum.inl i)
  · rw [LinearMap.toMatrixAlgEquiv'_apply, ← hl j]
    exact congrFun (hL (Pi.single j 1)) (Sum.inr i)
  · rw [LinearMap.toMatrixAlgEquiv'_apply, ← hr j]
    exact congrFun (hR (Pi.single j 1)) (Sum.inr i)

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- The definite spin factors surject onto the compact subgroup of
the linear split spin group. The scalar kernel consists precisely of
the diagonal pairs of scalar signs. -/
theorem exists_splitEvenSpin_linearCompactProduct
    {L R : Type*} [Group L] [Group R] [Nonempty J]
    (CPos : RealCoveringGroup.AlgebraicDoubleCover SO L)
    (CNeg : RealCoveringGroup.AlgebraicDoubleCover SO R)
    (ePos : L ≃* spinGroup Q₊) (eNeg : R ≃* spinGroup Q₋)
    (hzPos : (ePos CPos.z : CliffordAlgebra Q₊) = -1)
    (hzNeg : (eNeg CNeg.z : CliffordAlgebra Q₋) = -1)
    (hpPos : ∀ g, (CPos.proj g).val =
      LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₊ (ePos g) : Module.End ℝ (J → ℝ)))
    (hpNeg : ∀ g, (CNeg.proj g).val =
      LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₋ (eNeg g) : Module.End ℝ (J → ℝ))) :
    ∃ h : RealCoveringGroup.AlgebraicDoubleCover (splitEvenSpinBlockCompact (J := J)) (L × R),
      h.z = (CPos.z, CNeg.z) ∧
      ∀ u v, h.proj (u, v) =
        (⟨splitEvenSpinCompactProductHom (ePos u, eNeg v), by
          refine ⟨(CPos.proj u, CNeg.proj v), Units.ext ?_⟩
          rw [splitEvenSpinMatrixAction_product, ← hpPos, ← hpNeg]
          rfl⟩ : splitEvenSpinBlockCompact) := by
  let f : L × R →* spinGroup Q :=
    splitEvenSpinCompactProductHom.comp (ePos.prodCongr eNeg).toMonoidHom
  have hf (u : L) (v : R) :
      MatAction (f (u, v)) = Block (CPos.proj u, CNeg.proj v) := Units.ext (by
    change (MatAction (splitEvenSpinCompactProductHom (ePos u, eNeg v)) : Mat) = _
    rw [splitEvenSpinMatrixAction_product, ← hpPos, ← hpNeg]
    rfl)
  let p : L × R →* splitEvenSpinBlockCompact := f.codRestrict _
    (fun uv ↦ ⟨(CPos.proj uv.1, CNeg.proj uv.2), (hf uv.1 uv.2).symm⟩)
  have hQ : (Q).Nondegenerate := by
    letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
    apply bot_unique
    intro w hw
    rw [Submodule.mem_bot]
    funext i
    exact Pi.mem_spanSubset_iff.mp hw i (by cases i <;> norm_num)
  have hleft : (f (CPos.z, 1) : CliffordAlgebra Q) = -1 := by
    change CliffordAlgebra.map _ (ePos CPos.z : CliffordAlgebra Q₊) *
      CliffordAlgebra.map _ (eNeg 1 : CliffordAlgebra Q₋) = -1
    rw [hzPos, map_one eNeg]
    simp
  have hright : (f (1, CNeg.z) : CliffordAlgebra Q) = -1 := by
    change CliffordAlgebra.map _ (ePos 1 : CliffordAlgebra Q₊) *
      CliffordAlgebra.map _ (eNeg CNeg.z : CliffordAlgebra Q₋) = -1
    rw [hzNeg, map_one ePos]
    simp
  have hdiag : f (CPos.z, CNeg.z) = 1 := by
    rw [show (CPos.z, CNeg.z) = ((CPos.z, 1) : L × R) * (1, CNeg.z) by simp, map_mul]
    apply Subtype.ext
    change (f (CPos.z, 1) : CliffordAlgebra Q) * (f (1, CNeg.z) : CliffordAlgebra Q) = 1
    rw [hleft, hright, neg_mul_neg, one_mul]
  have hk (u v : spinGroup Q) (h : MatAction u = MatAction v) :
      ((u * v⁻¹ : spinGroup Q) : CliffordAlgebra Q) = 1 ∨
        ((u * v⁻¹ : spinGroup Q) : CliffordAlgebra Q) = -1 := by
    apply coe_eq_one_or_neg_one_of_spinVectorAction_eq_one Q hQ
    apply Units.ext
    apply LinearMap.toMatrixAlgEquiv'.injective
    have he : MatAction (u * v⁻¹) = MatAction 1 := by
      rw [map_mul, map_inv, h, mul_inv_cancel, map_one]
    have hm : LinearMap.toMatrixAlgEquiv'
        (spinVectorAction Q (u * v⁻¹) : Module.End ℝ (J ⊕ J → ℝ)) =
        LinearMap.toMatrixAlgEquiv'
          (spinVectorAction Q 1 : Module.End ℝ (J ⊕ J → ℝ)) :=
      congrArg (fun A : Matˣ ↦ (A : Mat)) he
    rw [map_one (spinVectorAction (Q))] at hm
    exact hm
  have hneg : (-1 : CliffordAlgebra Q) ≠ 1 := by
    intro H
    have hreal : (-1 : ℝ) = 1 :=
      (algebraMap ℝ (CliffordAlgebra Q)).injective (by simpa using H)
    norm_num at hreal
  have hsurj : Function.Surjective p := by
    intro x
    obtain ⟨⟨g, h⟩, hx⟩ := x.property
    obtain ⟨u, hu⟩ := CPos.surjective g
    obtain ⟨v, hv⟩ := CNeg.surjective h
    have hw := hf u v
    rw [hu, hv, hx] at hw
    rcases hk x.val (f (u, v)) hw.symm with h₁ | h₂
    · exact ⟨(u, v), Subtype.ext
        (mul_inv_eq_one.mp (Subtype.ext h₁)).symm⟩
    · have he : x.val * (f (u, v))⁻¹ = f (CPos.z, 1) :=
        Subtype.ext (h₂.trans hleft.symm)
      refine ⟨(CPos.z, 1) * (u, v), Subtype.ext ?_⟩
      change f ((CPos.z, 1) * (u, v)) = x.val
      rw [map_mul, ← he, inv_mul_cancel_right]
  let D : RealCoveringGroup.AlgebraicDoubleCover splitEvenSpinBlockCompact (L × R) :=
    { proj := p
      z := (CPos.z, CNeg.z)
      z_ne_one := fun H ↦ CPos.z_ne_one (congrArg Prod.fst H)
      z_mul_z := Prod.ext CPos.z_mul_z CNeg.z_mul_z
      z_central := fun uv ↦ Prod.ext (CPos.z_central uv.1) (CNeg.z_central uv.2)
      surjective := hsurj
      kernel_iff := by
        rintro ⟨u, v⟩
        constructor
        · intro H
          have H' : f (u, v) = 1 := congrArg Subtype.val H
          have He := hf u v
          rw [H', map_one] at He
          have H₀ : (CPos.proj u, CNeg.proj v) = (1 : SO × SO) :=
            orthogonalProductBlockUnits_injective (He.symm.trans (map_one Block).symm)
          rcases (CPos.kernel_iff u).mp (congrArg Prod.fst H₀) with rfl | rfl <;>
            rcases (CNeg.kernel_iff v).mp (congrArg Prod.snd H₀) with rfl | rfl
          · exact Or.inl rfl
          · exact (hneg (hright.symm.trans (congrArg Subtype.val H'))).elim
          · exact (hneg (hleft.symm.trans (congrArg Subtype.val H'))).elim
          · exact Or.inr rfl
        · rintro (H | H)
          · simpa [H] using map_one p
          · exact Subtype.ext (by change f (u, v) = 1; rw [H, hdiag]) }
  exact ⟨D, rfl, fun _ _ ↦ rfl⟩

section Topology

variable
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (1 : ℝ))))]
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))]
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : J ↦ (1 : ℝ)) (fun _ : J ↦ (-1 : ℝ)))))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : J ↦ (1 : ℝ)) (fun _ : J ↦ (-1 : ℝ)))))]

/-- Clifford multiplication of the two definite factors is continuous. -/
theorem continuous_splitEvenSpinCompactProductHom :
    Continuous (splitEvenSpinCompactProductHom (J := J)) := by
  let : FiniteDimensional ℝ (CliffordAlgebra Q) := finiteDimensional_cliffordAlgebra Q
  let : IsTopologicalRing (CliffordAlgebra Q) := IsModuleTopology.isTopologicalRing ℝ _
  have L : Continuous (fun uv : spinGroup Q₊ × spinGroup Q₋ ↦
      spinMap splitEvenSpinPositiveInclusion uv.1) :=
    (continuous_spinMap (splitEvenSpinPositiveInclusion (J := J))).comp continuous_fst
  have R : Continuous (fun uv : spinGroup Q₊ × spinGroup Q₋ ↦
      spinMap splitEvenSpinNegativeInclusion uv.2) :=
    (continuous_spinMap (splitEvenSpinNegativeInclusion (J := J))).comp continuous_snd
  exact ((continuous_subtype_val.comp L).mul (continuous_subtype_val.comp R)).subtype_mk _

end Topology

end Langlands.RealCoveringGroups
