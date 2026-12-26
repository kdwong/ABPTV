import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPlaneSubgroups
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinNormalizerComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticFamilyDifferential
import Mathlib.Topology.Separation.Connected

/-!
# The differential of a Clifford Spin family isomorphism

The Clifford vector action gives the differential into the diagonal
orthogonal Lie algebra. Plane subgroups give the elementary skew-adjoint
generators. The scalar kernel of the vector action gives injectivity.
-/

noncomputable section

open Matrix Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

/-- Real module topology of the Clifford algebra defining the spin group. -/
local instance spinCliffordTopology {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Q : QuadraticForm ℝ M) : TopologicalSpace (CliffordAlgebra Q) :=
  _root_.moduleTopology ℝ (CliffordAlgebra Q)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℝ
local notation "Q" s:arg => QuadraticMap.weightedSumSquares ℝ s
local notation "𝔰𝔬" s:arg => skewAdjointMatricesLieSubalgebra (Matrix.diagonal s)

attribute [local instance] LieRing.ofAssociativeRing

/-- Preservation of a diagonal quadratic form is the corresponding
matrix congruence identity. -/
theorem transpose_mul_diagonal_mul_eq (s : ι → ℝ) (A : Mat)
    (hA : ∀ v : ι → ℝ, (Q s) (A *ᵥ v) = (Q s) v) :
    Aᵀ * diagonal s * A = diagonal s := by
  have hp (v w : ι → ℝ) : QuadraticMap.polar (Q s) (A *ᵥ v) (A *ᵥ w) =
      QuadraticMap.polar (Q s) v w := by
    simp only [QuadraticMap.polar, ← Matrix.mulVec_add, hA]
  have he (B : Mat) (i j : ι) :
      QuadraticMap.polar (Q s) (B *ᵥ Pi.single i 1) (B *ᵥ Pi.single j 1) =
        2 * (Bᵀ * diagonal s * B) i j := by
    rw [polar_weightedSumSquares_real, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.col_apply, Matrix.col_apply]
    ring
  ext i j
  have h := (he A i j).symm.trans ((hp (Pi.single i 1) (Pi.single j 1)).trans
    (by simpa only [Matrix.one_mulVec, Matrix.transpose_one, one_mul, mul_one] using he 1 i j))
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h

private theorem mem_orthogonalLie_of_exp_smul (s : ι → ℝ) (X : Mat)
    (hX : ∀ t : ℝ, (NormedSpace.exp (t • X))ᵀ * diagonal s *
      NormedSpace.exp (t • X) = diagonal s) : X ∈ 𝔰𝔬 s := by
  let : CompleteSpace Mat := FiniteDimensional.complete ℝ Mat
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change Xᵀ * diagonal s = diagonal s * (-X)
  let T : Mat →L[ℝ] Mat := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  have h := hasDerivAt_exp_smul_const X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have ht := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have hd := (ht.mul_const (diagonal s)).mul h
  have he : (fun t : ℝ ↦ (NormedSpace.exp (t • X))ᵀ * diagonal s *
      NormedSpace.exp (t • X)) = fun _ : ℝ ↦ diagonal s := funext hX
  have hd' := hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq he.symm)
  have h0 := hd'.unique (hasDerivAt_const (0 : ℝ) (diagonal s))
  rw [mul_neg]
  apply add_eq_zero_iff_eq_neg.mp
  simp [T, NormedSpace.exp_zero] at h0
  change Xᵀ * diagonal s + diagonal s * X = 0 at h0
  exact h0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- A continuous group isomorphism with a diagonal Clifford Spin group
induces a Lie algebra isomorphism with the diagonal orthogonal Lie algebra.
The comparison intertwines the exponential lines under the vector action.

Blueprint: unitary_shimura.spin_family_differential
-/
theorem exists_orthogonalLieEquiv_of_continuous_spin_iso
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [Nontrivial ι] (s : ι → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    [TopologicalSpace (CliffordAlgebra (Q s))] [IsModuleTopology ℝ (CliffordAlgebra (Q s))]
    (e : G ≃ₜ* spinGroup (Q s)) :
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    ∃ d : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ 𝔰𝔬 s,
      ∀ (X : GroupLieAlgebra I G) (t : ℝ),
        LinearMap.toMatrixAlgEquiv'
            (spinVectorAction (Q s) (e (lieGroupExp (I := I) (t • X))) : Module.End ℝ (ι → ℝ)) =
          NormedSpace.exp (t • (d X : Mat)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace Mat := FiniteDimensional.complete ℝ Mat
  let : TopologicalSpace (Module.End ℝ (ι → ℝ)) := moduleTopology ℝ _
  let : IsModuleTopology ℝ (Module.End ℝ (ι → ℝ)) := ⟨rfl⟩
  let L : Module.End ℝ (ι → ℝ) ≃ₐ[ℝ] Mat := LinearMap.toMatrixAlgEquiv'
  let ψ : G →* (Module.End ℝ (ι → ℝ))ˣ :=
    (spinVectorAction (Q s)).comp e.toMulEquiv.toMonoidHom
  let ρ : G →* Matˣ := (Units.map L.toAlgHom.toMonoidHom).comp ψ
  have hψ : Continuous ψ := (continuous_spinVectorAction (Q s)).comp e.continuous
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L.toLinearMap
  have hρc : Continuous ρ := Units.continuous_iff.mpr
    ⟨hL.comp ((Units.continuous_iff.mp hψ).1), hL.comp ((Units.continuous_iff.mp hψ).2)⟩
  have hρ : ContMDiff I 𝓘(ℝ, Mat) ∞ ρ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ hρc
  let d : GroupLieAlgebra I G →ₗ⁅ℝ⁆ Mat :=
    LieGroups.unitsLieAlgebraEquiv.toLieHom.comp (LieGroups.homLieHom ρ hρ)
  have hdexp (X : GroupLieAlgebra I G) (t : ℝ) :
      (ρ (lieGroupExp (I := I) (t • X)) : Mat) = NormedSpace.exp (t • d X) := by
    rw [lieGroupExp_naturality ρ hρ, units_val_lieGroupExp]
    change NormedSpace.exp (d (t • X)) = _
    rw [map_smul]
  have hpres (g : G) (v : ι → ℝ) : (Q s) ((ρ g : Mat) *ᵥ v) = (Q s) v := by
    change (Q s) ((L (spinVectorAction (Q s) (e g) : Module.End ℝ (ι → ℝ))) *ᵥ v) = _
    rw [← Matrix.mulVecLin_apply]
    change (Q s) (Matrix.toLinAlgEquiv' (L _) v) = _
    dsimp only [L]
    rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    exact spinVectorAction_preserves (Q s) (e g) v
  have hmem (X : GroupLieAlgebra I G) : d X ∈ 𝔰𝔬 s := by
    apply mem_orthogonalLie_of_exp_smul
    intro t
    rw [← hdexp]
    exact transpose_mul_diagonal_mul_eq s _ (hpres _)
  let d' : GroupLieAlgebra I G →ₗ⁅ℝ⁆ 𝔰𝔬 s :=
    { toFun := fun X ↦ ⟨d X, hmem X⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add d X Y)
      map_smul' := fun c X ↦ Subtype.ext (map_smul d c X)
      map_lie' := fun {X Y} ↦ Subtype.ext (d.map_lie X Y) }
  have hs₀ (i : ι) : s i ≠ 0 := by rcases hs i with h | h <;> rw [h] <;> norm_num
  have hsign (i j : ι) : s j = s i ∨ s j = -s i := by
    rcases hs i with h | h <;> rcases hs j with h' | h' <;> simp [h, h']
  have hgen (i j : ι) : ∃ Y, d Y = orthogonalDiagonalGenerator s i j := by
    by_cases hij : i = j
    · subst j
      exact ⟨0, by simp [orthogonalDiagonalGenerator, div_self (hs₀ i)]⟩
    obtain ⟨r, hrc, hr⟩ := exists_spinCoordinateSubgroup_with_action_derivative s i j hij
      (hs₀ i) (hsign i j)
    let u : Multiplicative ℝ →ₜ* G :=
      { toMonoidHom := e.symm.toMulEquiv.toMonoidHom.comp r
        continuous_toFun := e.symm.continuous.comp hrc }
    let γ (t : ℝ) := u (Multiplicative.ofAdd t)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
      obtain ⟨Y, hY⟩ := exists_eq_mulInvariantOneParameterSubgroup (I := I) u
      have heq : γ = mulInvariantIntegralCurve Y 1 := by
        funext t
        exact DFunLike.congr_fun hY (Multiplicative.ofAdd t)
      rw [heq]
      exact contMDiff_mulInvariantIntegralCurve Y 1
    let Y : GroupLieAlgebra I G := mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)
    have hY (t : ℝ) : γ t = lieGroupExp (I := I) (t • Y) :=
      oneParameter_eq_lieGroupExp hγ u.map_one
        (fun a b ↦ u.map_mul (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)) t
    have heq (p k : ι) (t : ℝ) : NormedSpace.exp (t • d Y) p k =
        (spinVectorAction (Q s) (r (Multiplicative.ofAdd t)) : Module.End ℝ (ι → ℝ))
          (Pi.single k 1) p := by
      rw [← hdexp, ← hY]
      change L (spinVectorAction (Q s) (e (e.symm (r (Multiplicative.ofAdd t)))) :
        Module.End ℝ (ι → ℝ)) p k = _
      simp only [L, e.apply_symm_apply, LinearMap.toMatrixAlgEquiv'_apply]
    have hdY : d Y = (2 : ℝ) • orthogonalDiagonalGenerator s i j := by
      ext p k
      let F : Mat →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ p k).toContinuousLinearMap
      let H : (ι → ℝ) →L[ℝ] ℝ := (LinearMap.proj p).toContinuousLinearMap
      have h₁ := hasDerivAt_exp_smul_const (d Y) (0 : ℝ)
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h₁
      have h₂ := F.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₁
      have h₃ := H.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hr (Pi.single k 1))
      have he' : (fun t : ℝ ↦ F (NormedSpace.exp (t • d Y))) =
          fun t : ℝ ↦ H ((spinVectorAction (Q s) (r (Multiplicative.ofAdd t)) :
            Module.End ℝ (ι → ℝ)) (Pi.single k 1)) := funext (heq p k)
      have hh := (h₂.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq he'.symm)).unique h₃
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hh
      exact hh
    exact ⟨(2 : ℝ)⁻¹ • Y, by rw [map_smul, hdY, smul_smul]; norm_num⟩
  have hd' : Function.Surjective d' := by
    intro X
    choose Y hY using hgen
    refine ⟨(1 / 2 : ℝ) • ∑ i, ∑ j, (X : Mat) j i • Y i j, Subtype.ext ?_⟩
    change d ((1 / 2 : ℝ) • ∑ i, ∑ j, (X : Mat) j i • Y i j) = (X : Mat)
    simp only [map_smul, map_sum, hY]
    exact (orthogonalDiagonal_eq_sum_generators s hs₀ X X.property).symm
  have hdi : Function.Injective d := by
    refine (injective_iff_map_eq_zero d).mpr fun X hX ↦ ?_
    have hQ : (Q s).Nondegenerate := by
      let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
      rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
      apply bot_unique
      intro v hv
      rw [Submodule.mem_bot]
      ext i
      exact Pi.mem_spanSubset_iff.mp hv i (hs₀ i)
    let γ (t : ℝ) := lieGroupExp (I := I) (t • X)
    let c (x : G) := (e x : CliffordAlgebra (Q s))
    have hc : Function.Injective c := Subtype.val_injective.comp e.injective
    have hz (t : ℝ) : ρ (γ t) = 1 := by
      apply Units.ext
      change (ρ (γ t) : Mat) = 1
      simpa only [γ, hX, smul_zero, NormedSpace.exp_zero] using hdexp X t
    have hψ1 (t : ℝ) : ψ (γ t) = 1 := by
      apply Units.ext
      apply L.injective
      exact (congrArg Units.val (hz t)).trans (map_one L).symm
    have hfin : (Set.range γ).Finite := by
      apply Set.Finite.of_finite_image (f := c) _ hc.injOn
      refine ((Set.finite_singleton (-1 : CliffordAlgebra (Q s))).insert 1).subset ?_
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      rcases coe_eq_one_or_neg_one_of_spinVectorAction_eq_one (Q s) hQ (e (γ t))
        (hψ1 t) with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa only [Set.mem_singleton_iff] using h)
    have hconn : IsPreconnected (Set.range γ) :=
      isPreconnected_range (contMDiff_lieGroupExp_smul (I := I) X).continuous
    have hconst : (Set.range γ).Subsingleton := by
      by_contra h
      exact (hconn.infinite_of_nontrivial (Set.not_subsingleton_iff.mp h)) hfin
    have hγ : γ = fun _ ↦ (1 : G) := by
      funext t
      have h := hconst (Set.mem_range_self t) (Set.mem_range_self (0 : ℝ))
      simpa only [γ, zero_smul, lieGroupExp_zero] using h
    have hd := mfderiv_lieGroupExp_smul_zero (I := I) X
    change mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X at hd
    rw [hγ, mfderiv_const] at hd
    exact hd.symm
  exact ⟨LieEquiv.ofBijective d' ⟨fun X Y h ↦ hdi (congrArg Subtype.val h), hd'⟩, hdexp⟩

/-- The signed diagonal form of the original split Spin family gives the
classical split orthogonal Lie algebra of type B.

Blueprint: unitary_shimura.spin_family_differential
-/
theorem nonempty_typeBLieEquiv_of_continuous_spin_iso
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    (r : ℕ) (hr : 1 ≤ r)
    [TopologicalSpace (CliffordAlgebra (Q (Sum.elim (fun _ : Fin (r + 1) ↦ (1 : ℝ))
      (fun _ : Fin r ↦ (-1 : ℝ)))))]
    [IsModuleTopology ℝ (CliffordAlgebra (Q (Sum.elim (fun _ : Fin (r + 1) ↦ (1 : ℝ))
      (fun _ : Fin r ↦ (-1 : ℝ)))))]
    (e : G ≃ₜ* spinGroup (Q (Sum.elim (fun _ : Fin (r + 1) ↦ (1 : ℝ))
      (fun _ : Fin r ↦ (-1 : ℝ))))) :
    Nonempty (GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.typeB (Fin r) ℝ) := by
  let s := Sum.elim (fun _ : Fin (r + 1) ↦ (1 : ℝ)) (fun _ : Fin r ↦ (-1 : ℝ))
  let : Nontrivial (Fin (r + 1) ⊕ Fin r) :=
    nontrivial_of_ne (.inl 0) (.inr ⟨0, by omega⟩) (by simp)
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨d, _⟩ := exists_orthogonalLieEquiv_of_continuous_spin_iso I s
    (fun i ↦ by cases i <;> simp [s]) e
  let fPos : Fin (r + 1) ≃ Unit ⊕ Fin r := (finCongr (Nat.add_comm r 1)).trans
    ((finSumFinEquiv (m := 1) (n := r)).symm.trans
      (Equiv.sumCongr finOneEquiv (Equiv.refl _)))
  let f : Fin (r + 1) ⊕ Fin r ≃ (Unit ⊕ Fin r) ⊕ Fin r := Equiv.sumCongr fPos (Equiv.refl _)
  let F := Matrix.reindexAlgEquiv ℝ ℝ f
  have hF : F (diagonal s) = LieAlgebra.Orthogonal.indefiniteDiagonal (Unit ⊕ Fin r) (Fin r) ℝ := by
    ext i j
    simp only [F, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply, f.symm.injective.eq_iff]
    congr 1
    cases i <;> rfl
  let g := skewAdjointMatricesLieSubalgebraEquivTranspose (diagonal s) F
    (Matrix.transpose_reindex _ _)
  have he : skewAdjointMatricesLieSubalgebra (F (diagonal s)) =
      LieAlgebra.Orthogonal.so' (Unit ⊕ Fin r) (Fin r) ℝ := by
    simp only [hF, LieAlgebra.Orthogonal.so']
  exact ⟨d.trans (g.trans ((LieEquiv.ofEq _ _ (by rw [he])).trans
    (LieAlgebra.Orthogonal.typeBEquivSo' (Fin r) ℝ).symm))⟩

end Langlands.RealCoveringGroups
