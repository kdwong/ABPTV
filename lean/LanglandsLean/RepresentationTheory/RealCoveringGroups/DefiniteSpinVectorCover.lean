import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinOrthogonalSummands
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPathConnected
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinFamilyDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalConnected
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverDifference

/-! # The definite Clifford spin group covers the special orthogonal group -/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Q[" s "]" => QuadraticMap.weightedSumSquares ℝ (fun _ : ι ↦ s)
local notation "M" => Matrix ι ι ℝ
local notation "SO" => Matrix.specialOrthogonalGroup ι ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so ι ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

attribute [local instance] LieRing.ofAssociativeRing

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

omit [DecidableEq ι] in
theorem nondegenerate_definiteWeightedSumSquares (s : ℝ) (hs : s ≠ 0) :
    (Q[s]).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
  apply bot_unique
  intro v hv
  rw [Submodule.mem_bot]
  funext i
  exact Pi.mem_spanSubset_iff.mp hv i hs

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The compact definite spin vector action is a connected twofold
covering. Its covering involution is the actual Clifford scalar. -/
theorem exists_definiteSpin_vectorCover
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    (s : ℝ) (hs : s = 1 ∨ s = -1) (hn : 1 < Fintype.card ι)
    [TopologicalSpace (CliffordAlgebra Q[s])] [IsModuleTopology ℝ (CliffordAlgebra Q[s])]
    (e : G ≃ₜ* spinGroup Q[s]) :
    ∃ C : RealCoveringGroup.AlgebraicDoubleCover SO G,
      IsLocalDiffeomorph I Iₒ ∞ C.proj ∧ IsCoveringMap (C.proj : G → SO) ∧
      (e C.z : CliffordAlgebra Q[s]) = -1 ∧
      ∀ g, (C.proj g).val =
        LinearMap.toMatrixAlgEquiv' (spinVectorAction Q[s] (e g) : Module.End ℝ (ι → ℝ)) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : CompleteSpace ↥S := FiniteDimensional.complete ℝ _
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : IsTopologicalGroup SO := topologicalGroup_of_lieGroup Iₒ ∞
  let : PathConnectedSpace SO := pathConnectedSpace_standardSpecialOrthogonal
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn
  let : PathConnectedSpace (spinGroup Q[s]) := pathConnectedSpace_definite_spinGroup s hs hn
  let : ConnectedSpace G := e.symm.surjective.connectedSpace e.symm.continuous
  let : TopologicalSpace (Module.End ℝ (ι → ℝ)) := moduleTopology ℝ _
  let : IsModuleTopology ℝ (Module.End ℝ (ι → ℝ)) := ⟨rfl⟩
  let L : Module.End ℝ (ι → ℝ) ≃ₐ[ℝ] M := LinearMap.toMatrixAlgEquiv'
  let A : G →* M := L.toMonoidHom.comp
    ((Units.coeHom _).comp ((spinVectorAction Q[s]).comp e.toMulEquiv.toMonoidHom))
  have hA : Continuous A := (IsModuleTopology.continuous_of_linearMap L.toLinearMap).comp
    (Units.continuous_val.comp ((continuous_spinVectorAction Q[s]).comp e.continuous))
  have hsn : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hform (g : G) : (A g)ᵀ * A g = 1 := by
    have h := transpose_mul_diagonal_mul_eq (fun _ : ι ↦ s) (A g) (by
      intro v
      rw [← Matrix.mulVecLin_apply]
      change Q[s] ((Matrix.toLinAlgEquiv' (L _)) v) = Q[s] v
      rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
      exact spinVectorAction_preserves Q[s] (e g) v)
    have hsId : Matrix.diagonal (fun _ : ι ↦ s) = s • (1 : M) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsId, Matrix.mul_smul, Matrix.smul_mul, mul_one] at h
    exact smul_right_injective M hsn h
  have hdetSq (g : G) : (A g).det * (A g).det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det (hform g)
  have hdet (g : G) : (A g).det = 1 := by
    let f (x : G) := (A x).det
    have hf : Continuous f := continuous_id.matrix_det.comp hA
    have hfin : (Set.range f).Finite :=
      ((Set.finite_singleton (-1 : ℝ)).insert 1).subset (by
        rintro _ ⟨x, rfl⟩
        rcases mul_self_eq_one_iff.mp (hdetSq x) with h | h
        · exact Or.inl h
        · exact Or.inr h)
    have hsub : (Set.range f).Subsingleton := by
      by_contra h
      exact (isPreconnected_range hf).infinite_of_nontrivial (Set.not_subsingleton_iff.mp h) hfin
    simpa [f] using hsub (Set.mem_range_self g) (Set.mem_range_self (1 : G))
  let p : G →* SO := A.codRestrict SO (fun g ↦ Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' ι ℝ).mpr (hform g), hdet g⟩)
  have hp : Continuous p := hA.subtype_mk _
  have hps : ContMDiff I Iₒ ∞ p := TauCeti.Lie.contMDiff_of_continuous_monoidHom p hp
  obtain ⟨d, hd⟩ := exists_orthogonalLieEquiv_of_continuous_spin_iso I (fun _ : ι ↦ s)
    (fun _ ↦ hs) e
  let δ := LieGroups.homLieDifferential (I := I) (J := Iₒ) p
  let tangentMatrix (Y : GroupLieAlgebra Iₒ SO) : M := (show ↥S from Y).val
  have hδ (X : GroupLieAlgebra I G) : (d X : M) = (2 : ℝ) • tangentMatrix (δ X) := by
    let γ (t : ℝ) := p (lieGroupExp (I := I) (t • X))
    have hγ : ContMDiff 𝓘(ℝ, ℝ) Iₒ ∞ γ := hps.comp (contMDiff_lieGroupExp_smul X)
    have hγ₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
    have hcurve := hasDerivAt_specialOrthogonalCayley_curve γ hγ hγ₀
    have hD : mfderiv 𝓘(ℝ, ℝ) Iₒ γ 0 (1 : ℝ) = δ X := by
      let u (t : ℝ) := lieGroupExp (I := I) (t • X)
      have he := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := Iₒ)
        (x := (0 : ℝ)) (f := u) (g := p) (hps.mdifferentiableAt (by simp))
        ((contMDiff_lieGroupExp_smul X).mdifferentiableAt (by simp))
        (show u 0 = 1 by simp [u, lieGroupExp_zero]) (1 : ℝ)
      rw [mfderiv_lieGroupExp_smul_zero] at he
      exact he
    rw [hD] at hcurve
    have hmatrix : (fun t ↦ (γ t : M)) = fun t : ℝ ↦ NormedSpace.exp (t • (d X : M)) :=
      funext (hd X)
    rw [hmatrix] at hcurve
    have hD' := hasDerivAt_exp_smul_const (d X : M) (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hD'
    exact hD'.unique hcurve
  have hδbij : Function.Bijective δ := by
    constructor
    · intro X Y h
      apply d.injective
      apply Subtype.ext
      change (d X : M) = (d Y : M)
      rw [hδ, hδ, h]
    · intro Y
      have hY : (2 : ℝ) • tangentMatrix Y ∈
          skewAdjointMatricesLieSubalgebra (Matrix.diagonal fun _ : ι ↦ s) := by
        rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
        have hskew : (tangentMatrix Y)ᵀ = -tangentMatrix Y :=
          (LieAlgebra.Orthogonal.mem_so ι ℝ _).mp (show ↥S from Y).property
        have hsId : Matrix.diagonal (fun _ : ι ↦ s) = s • (1 : M) := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
        simp only [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.transpose_smul, hskew,
          ← smul_neg, hsId, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_smul,
          mul_comm (2 : ℝ) s]
      obtain ⟨X, hX⟩ := d.surjective ⟨_, hY⟩
      refine ⟨X, Subtype.ext (smul_right_injective M (by norm_num : (2 : ℝ) ≠ 0) ?_)⟩
      exact (hδ X).symm.trans (congrArg Subtype.val hX)
  have hlocal := LieGroups.isLocalDiffeomorph_hom_of_bijective_differential p hps hδbij
  have hsurj := LieGroups.surjective_hom_of_isLocalHomeomorph p hlocal.isLocalHomeomorph
  have hcov := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph p hlocal.isLocalHomeomorph hsurj
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  let a : ι → ℝ := Pi.single i 1
  have ha : Q[s] a = s := by
    simp only [QuadraticMap.weightedSumSquares_apply, a]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have has : Q[s] a = 1 ∨ Q[s] a = -1 := by rwa [ha]
  let z₀ := spinScalarNegOne a has
  let z := e.symm z₀
  have hz : e z = z₀ := e.apply_symm_apply z₀
  have hpz : p z = 1 := by
    apply Subtype.ext
    change L (spinVectorAction Q[s] (e z) : Module.End ℝ (ι → ℝ)) = 1
    rw [hz, spinVectorAction_scalarNegOne]
    exact map_one L
  let C : RealCoveringGroup.AlgebraicDoubleCover SO G :=
    { proj := p
      z := z
      z_ne_one := fun h ↦ spinScalarNegOne_ne_one a has
        (hz.symm.trans ((congrArg e h).trans e.map_one))
      z_mul_z := e.injective (by rw [map_mul, hz, spinScalarNegOne_mul_self, map_one])
      z_central := fun g ↦ (Subgroup.mem_center_iff.mp
        (LieGroups.ker_le_center_of_isCoveringMap p hcov hpz) g).symm
      surjective := hsurj
      kernel_iff := by
        intro g
        constructor
        · intro hg
          have h : spinVectorAction Q[s] (e g) = 1 := by
            have hm : A g = 1 := congrArg (fun u : SO ↦ u.val) hg
            apply Units.ext
            exact L.injective (hm.trans (map_one L).symm)
          rcases coe_eq_one_or_neg_one_of_spinVectorAction_eq_one Q[s]
            (nondegenerate_definiteWeightedSumSquares s hsn) (e g) h with h₁ | h₂
          · exact Or.inl (e.injective (Subtype.ext (h₁.trans (congrArg Subtype.val e.map_one).symm)))
          · exact Or.inr (e.injective (Subtype.ext (h₂.trans
              (congrArg Subtype.val hz).symm)))
        · rintro (rfl | rfl)
          · exact map_one p
          · exact hpz }
  exact ⟨C, hlocal, hcov, congrArg Subtype.val hz, fun _ ↦ rfl⟩

end Langlands.RealCoveringGroups
