import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactLieAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicSimultaneousWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneTorusReflection

/-! # Conjugacy and spectra of coordinate-plane generators in type A -/

noncomputable section

open Matrix Module
open scoped Matrix.Norms.Operator ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "R" => Matrix ι ι ℝ
local notation "K" => specialLinearOrthogonalSubgroup ι
local notation "X[" i "," j "]" =>
  (Matrix.single i j (1 : ℝ) - Matrix.single j i 1 : R)

private theorem mul_single_mul_transpose_of_signed_columns
    (P : R) (σ : Equiv.Perm ι) (d : ι → ℤˣ)
    (hP : ∀ i j, P i j = if i = σ j then ((d j : ℤ) : ℝ) else 0)
    (i j : ι) :
    P * Matrix.single i j 1 * Pᵀ =
      Matrix.single (σ i) (σ j) (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) := by
  have h (a b : ι) : ((P * Matrix.single i j 1 * Pᵀ : R) a b) = P a i * P b j := by
    have hcol : ∀ s, ((P * Matrix.single i j 1 : R) a s) = if s = j then P a i else 0 := by
      intro s
      by_cases hs : s = j
      · subst s
        simp
      · simp [Matrix.mul_single_apply_of_ne _ i j a _ hs P, hs]
    rw [Matrix.mul_apply]
    simp only [hcol, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Matrix.transpose_apply]
  ext a b
  rw [h, hP a i, hP b j]
  by_cases ha : a = σ i <;> by_cases hb : b = σ j <;>
    simp [Matrix.single, ha, hb, eq_comm]

private theorem conjugate_skew_of_signed_columns
    (P : R) (σ : Equiv.Perm ι) (d : ι → ℤˣ)
    (hP : ∀ i j, P i j = if i = σ j then ((d j : ℤ) : ℝ) else 0)
    (i j : ι) :
    P * X[i,j] * Pᵀ = X[σ i,σ j] ∨ P * X[i,j] * Pᵀ = -X[σ i,σ j] := by
  simp only [mul_sub, sub_mul, mul_single_mul_transpose_of_signed_columns P σ d hP]
  have h : (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) = 1 ∨
      (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) = -1 := by
    rcases Int.units_eq_one_or (d i) with hi | hi <;>
      rcases Int.units_eq_one_or (d j) with hj | hj <;> norm_num [hi, hj]
  rw [mul_comm ((d j : ℤ) : ℝ) ((d i : ℤ) : ℝ)]
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, ← Matrix.single_neg, ← Matrix.single_neg, neg_sub_neg, neg_sub])

private theorem coordinatePlaneRotation_matrix_add {β : Type*} [Fintype β] [DecidableEq β]
    (e : (Fin 2 ⊕ β) ≃ ι) (t : ℝ) :
    (typeACompactPlaneRotation e t).val =
      1 + (Real.cos t - 1) •
        (Matrix.single (e (.inl 0)) (e (.inl 0)) 1 + Matrix.single (e (.inl 1)) (e (.inl 1)) 1) +
        Real.sin t • X[e (.inl 0), e (.inl 1)] := by
  rw [typeACompactPlaneRotation_matrix]
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.single_apply, e.injective.eq_iff]
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [sl2Rotation]
  · fin_cases i <;> simp
  · fin_cases j <;> simp
  · simp [Matrix.one_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The full curves of any two ordered coordinate-plane rotations
are conjugate in the special orthogonal group up to reversal.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_typeACompactPlaneRotation_conjugate
    {β δ : Type*} [Fintype β] [DecidableEq β] [Fintype δ] [DecidableEq δ]
    (e : (Fin 2 ⊕ β) ≃ ι) (f : (Fin 2 ⊕ δ) ≃ ι) :
    ∃ (g : Matrix.specialOrthogonalGroup ι ℝ) (u : ℝ), (u = 1 ∨ u = -1) ∧
      ∀ t, typeACompactPlaneRotation f t = g * typeACompactPlaneRotation e (u * t) * g⁻¹ := by
  let a := e (.inl 0)
  let b := e (.inl 1)
  let i := f (.inl 0)
  let j := f (.inl 1)
  have hab : a ≠ b := e.injective.ne (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h))
  have hij : i ≠ j := f.injective.ne (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h))
  let : Nonempty ι := ⟨a⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (![a, b] : Fin 2 → ι) ![i, j]
    (by intro u v he; fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
    (by intro u v he; fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
  have ha : σ a = i := hσ 0
  have hb : σ b = j := hσ 1
  obtain ⟨P, d, hP, hd⟩ := exists_specialOrthogonal_signedPermutation σ
  let g : Matrix.specialOrthogonalGroup ι ℝ := ⟨P, hP⟩
  have hPP : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hP).1
  have hgi : (g⁻¹).val = Pᵀ := by
    have he : P * (g⁻¹).val = 1 :=
      congrArg (fun z : Matrix.specialOrthogonalGroup ι ℝ ↦ z.val) (mul_inv_cancel g)
    exact (Matrix.inv_eq_right_inv he).symm.trans (Matrix.inv_eq_right_inv hPP)
  let A (x y : ι) : R := Matrix.single x x 1 + Matrix.single y y 1
  have hs (x : ι) : (((d x : ℤ) : ℝ) * ((d x : ℤ) : ℝ)) = 1 := by
    rcases Int.units_eq_one_or (d x) with h | h <;> norm_num [h]
  have hA : P * A a b * Pᵀ = A i j := by
    simp only [A, mul_add, add_mul, mul_single_mul_transpose_of_signed_columns P σ d hd,
      ha, hb, hs]
  have hX : P * X[a,b] * Pᵀ = X[i,j] ∨ P * X[a,b] * Pᵀ = -X[i,j] := by
    simpa only [ha, hb] using conjugate_skew_of_signed_columns P σ d hd a b
  have he (t : ℝ) : (g * typeACompactPlaneRotation e t * g⁻¹).val =
      1 + (Real.cos t - 1) • A i j + Real.sin t • (P * X[a,b] * Pᵀ) := by
    change P * (typeACompactPlaneRotation e t).val * (g⁻¹).val = _
    rw [hgi, coordinatePlaneRotation_matrix_add]
    change P * (1 + (Real.cos t - 1) • A a b + Real.sin t • X[a,b]) * Pᵀ = _
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hPP, hA]
  rcases hX with hX | hX
  · refine ⟨g, 1, Or.inl rfl, fun t ↦ Subtype.ext ?_⟩
    rw [one_mul, he, hX, coordinatePlaneRotation_matrix_add]
  · refine ⟨g, -1, Or.inr rfl, fun t ↦ Subtype.ext ?_⟩
    rw [neg_one_mul, he, hX, Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, neg_neg,
      coordinatePlaneRotation_matrix_add]

section Compact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(specialLinearOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup ι)]
  [T2Space ↥(specialLinearOrthogonalSubgroup ι)]

local notation "𝔨" => GroupLieAlgebra I K

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local instance : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
private theorem matrixDerivative_lieAdjoint
    (D : 𝔨 →ₗ⁅ℝ⁆ R)
    (hD : ∀ (η : ℝ → K) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1) (p q : ι),
      HasDerivAt (fun t ↦ (η t).val.val p q) (D (rootCompactGenerator η h₀) p q) 0)
    (g : K) (Y : 𝔨) :
    D (LieGroups.lieAdjoint (I := I) g Y) = g.val.val * D Y * (g⁻¹ : K).val.val := by
  let γ : ℝ → K := fun t ↦ lieGroupExp (I := I) (t • Y)
  let η : ℝ → K := fun t ↦ lieGroupExp (I := I) (t • LieGroups.lieAdjoint (I := I) g Y)
  have hγ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hη : η 0 = 1 := by simp [η, lieGroupExp_zero]
  have hdγ (a b : ι) : HasDerivAt (fun t ↦ (γ t).val.val a b) (D Y a b) 0 := by
    have h := hD γ (contMDiff_lieGroupExp_smul _) hγ a b
    have hY : rootCompactGenerator γ hγ = Y := mfderiv_lieGroupExp_smul_zero Y
    rwa [hY] at h
  have hdη (a b : ι) :
      HasDerivAt (fun t ↦ (η t).val.val a b) (D (LieGroups.lieAdjoint (I := I) g Y) a b) 0 := by
    have h := hD η (contMDiff_lieGroupExp_smul _) hη a b
    have hY : rootCompactGenerator η hη = LieGroups.lieAdjoint (I := I) g Y :=
      mfderiv_lieGroupExp_smul_zero _
    rwa [hY] at h
  have hconj (t : ℝ) : η t = g * γ t * g⁻¹ := by
    have h := lieGroupExp_naturality (MulAut.conj g).toMonoidHom
      (LieGroups.contMDiff_conjugation (I := I) g) (t • Y)
    change g * γ t * g⁻¹ =
      lieGroupExp (I := I) (LieGroups.lieAdjoint (I := I) g (t • Y)) at h
    rw [map_smul] at h
    exact h.symm
  ext a b
  apply (hdη a b).unique
  have he (t : ℝ) : (η t).val.val a b =
      ∑ k, (∑ l, g.val.val a l * (γ t).val.val l k) * (g⁻¹ : K).val.val k b := by
    rw [hconj]
    change ((g.val.val * (γ t).val.val) * (g⁻¹ : K).val.val) a b = _
    simp only [Matrix.mul_apply]
  simp only [he, Matrix.mul_apply]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (HasDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ (hdγ l k).const_mul (g.val.val a l)).mul_const _

set_option backward.isDefEq.respectTransparency false in
/-- Every ordered coordinate-plane generator is conjugate up to sign to any
one coordinate-plane generator under the compact special orthogonal group.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_typeA_lieAdjoint_skew_plane
    (D : 𝔨 →ₗ⁅ℝ⁆ R)
    (hD : ∀ (η : ℝ → K) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1) (p q : ι),
      HasDerivAt (fun t ↦ (η t).val.val p q) (D (rootCompactGenerator η h₀) p q) 0)
    (Y : 𝔨) (a b i j : ι) (hab : a ≠ b) (hij : i ≠ j)
    (hY : D Y = X[a,b]) :
    ∃ g : K, D (LieGroups.lieAdjoint (I := I) g Y) = X[i,j] ∨
      D (LieGroups.lieAdjoint (I := I) g Y) = -X[i,j] := by
  let : Nonempty ι := ⟨a⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (![a, b] : Fin 2 → ι) ![i, j]
    (by intro u v he; fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
    (by intro u v he; fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
  have ha : σ a = i := hσ 0
  have hb : σ b = j := hσ 1
  obtain ⟨P, d, hP, hd⟩ := exists_specialOrthogonal_signedPermutation σ
  let g := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := ι) ⟨P, hP⟩
  have hg : g.val.val = P := rfl
  have hgi : (g⁻¹ : K).val.val = Pᵀ := by
    have h₁ : P * (g⁻¹ : K).val.val = 1 := by
      rw [← hg]
      change (g * g⁻¹ : K).val.val = 1
      rw [mul_inv_cancel]
      rfl
    have h₂ : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hP).1
    exact (Matrix.inv_eq_right_inv h₁).symm.trans (Matrix.inv_eq_right_inv h₂)
  refine ⟨g, ?_⟩
  rw [matrixDerivative_lieAdjoint D hD, hg, hgi, hY]
  simpa only [ha, hb] using conjugate_skew_of_signed_columns P σ d hd a b


section Spectrum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- A bound on the imaginary differential of one coordinate-plane
generator gives the same bound on every coordinate-plane generator.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem typeA_planeGenerator_level_iff
    (D : 𝔨 →ₗ⁅ℝ⁆ R) (hDi : Function.Injective D)
    (hD : ∀ (η : ℝ → K) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1) (p q : ι),
      HasDerivAt (fun t ↦ (η t).val.val p q) (D (rootCompactGenerator η h₀) p q) 0)
    (Y Z : 𝔨) (a b i j : ι) (hab : a ≠ b) (hij : i ≠ j)
    (hY : D Y = X[a,b]) (hZ : D Z = X[i,j])
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (c : ℝ) :
    (∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ Y).HasEigenvalue z → ‖z‖ ≤ c) ↔
      ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ Z).HasEigenvalue z → ‖z‖ ≤ c := by
  obtain ⟨g, hg⟩ := exists_typeA_lieAdjoint_skew_plane D hD Y a b i j hab hij hY
  let L := imaginaryFiniteRepresentationDifferential hV ρ hρ
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g)
  let Y' := LieGroups.lieAdjoint (I := I) g Y
  have heval (v : V) : e v = ρ g v := rfl
  have he (v : V) : e (L Y v) = L Y' (e v) := by
    simp only [heval, L, imaginaryFiniteRepresentationDifferential_apply, map_smul]
    congr 1
    exact (finiteRepresentationDifferential_lieAdjoint hV ρ hρ g Y v).symm
  have he' (v : V) : e.symm (L Y' v) = L Y (e.symm v) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hs (z : ℂ) : (L Y).HasEigenvalue z ↔ (L Y').HasEigenvalue z := by
    constructor
    · rintro hz
      obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := e v) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, ← he, hv.apply_eq_smul, map_smul]
      · exact fun h ↦ hv.2 (e.injective (h.trans (map_zero e).symm))
    · rintro hz
      obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm v) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, ← he', hv.apply_eq_smul, map_smul]
      · exact fun h ↦ hv.2 (e.symm.injective (h.trans (map_zero e.symm).symm))
  change (∀ z, (L Y).HasEigenvalue z → ‖z‖ ≤ c) ↔
    ∀ z, (L Z).HasEigenvalue z → ‖z‖ ≤ c
  rcases hg with hg | hg
  · have h : Y' = Z := hDi (hg.trans hZ.symm)
    simpa only [h] using forall_congr' (fun z ↦ imp_congr (hs z) Iff.rfl)
  · have h : Y' = -Z := hDi (by rw [hg, map_neg, hZ])
    have hz' (z : ℂ) : (L Y).HasEigenvalue z ↔ (L Z).HasEigenvalue (-z) := by
      simpa only [h, L, imaginaryFiniteRepresentationDifferential_neg, Module.End.hasEigenvalue_neg_iff]
        using hs z
    constructor
    · intro hb z hz
      simpa only [norm_neg] using hb (-z) ((hz' (-z)).mpr (by simpa only [neg_neg] using hz))
    · intro hb z hz
      simpa only [norm_neg] using hb (-z) ((hz' z).mp hz)


section WeightDecomposition

variable {β κ : Type*} [Fintype β] [DecidableEq β]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The disjoint standard rotation planes give the simultaneous integral
weights of a smooth compact representation. A bound along one standard plane
suffices to bound every coordinate of every occurring weight.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem typeA_iSup_jointBoundedPlaneWeights_eq_top
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val p q))
    (Y : 𝔨) (a b : ι) (hab : a ≠ b)
    (D : 𝔨 →ₗ⁅ℝ⁆ R) (hDi : Function.Injective D)
    (hD : ∀ (η : ℝ → K) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h₀ : η 0 = 1) (p q : ι),
      HasDerivAt (fun t ↦ (η t).val.val p q) (D (rootCompactGenerator η h₀) p q) 0)
    (hY : D Y = X[a,b])
    (e : κ → (Fin 2 ⊕ β) ≃ ι)
    (hpair : ∀ i j, i ≠ j → ∀ u v : Fin 2, e i (.inl u) ≠ e j (.inl v))
    (γ : κ → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h₀ : ∀ i, γ i 0 = 1)
    (hγ : ∀ i t, (γ i t).val = specialOrthogonalToSpecialLinear ι (typeACompactPlaneRotation (e i) t))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ Y).HasEigenvalue z → ‖z‖ ≤ 2) :
    let L (i : κ) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ i) (h₀ i))
    (⨆ (m : {m : κ → ℤ // ∀ i, |m i| ≤ 2}), ⨅ i,
      (L i).eigenspace (-Complex.I * (m.val i : ℂ))) = ⊤ := by
  let u (i : κ) := e i (.inl 0)
  let v (i : κ) := e i (.inl 1)
  let Z (i : κ) : 𝔨 := rootCompactGenerator (I := I) (γ i) (h₀ i)
  have hZ (i : κ) : D (Z i) = X[u i,v i] :=
    typeA_compactMatrixLieDifferential_plane D (e i) (γ i) (h₀ i) (hD _ (hs i) (h₀ i)) (hγ i)
  have huv (i : κ) : u i ≠ v i :=
    fun h ↦ by simpa using (Sum.inl.inj ((e i).injective h) : (0 : Fin 2) = 1)
  have hm (i : κ) (s t : ℝ) : γ i (s + t) = γ i s * γ i t := by
    apply Subtype.ext
    change (γ i (s + t)).val = (γ i s).val * (γ i t).val
    rw [hγ, hγ, hγ, typeACompactPlaneRotation_add, map_mul]
  have hp (i : κ) : γ i (2 * Real.pi) = 1 := by
    apply Subtype.ext
    rw [hγ, typeACompactPlaneRotation_two_pi, map_one]
    rfl
  let : CompleteSpace R := FiniteDimensional.complete ℝ R
  let q : K →* R :=
    { toFun := fun g ↦ g.val.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let f : (ι → ι → ℝ) →L[ℝ] R := (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hq : ContMDiff I 𝓘(ℝ, R) ∞ q.toHomUnits := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact f.contMDiff.comp (contMDiff_pi_space.mpr fun r ↦ contMDiff_pi_space.mpr (hEntry r))
  have hqi : Function.Injective q.toHomUnits := fun _ _ ht ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : Rˣ ↦ (x : R)) ht))
  have hc (i j : κ) (s t : ℝ) : Commute (γ i s) (γ j t) := by
    by_cases hij : i = j
    · subst j
      change γ i s * γ i t = γ i t * γ i s
      rw [← hm, ← hm, add_comm s t]
    have huv₁ : u i ≠ v j := hpair i j hij 0 1
    have huv₂ : v i ≠ u j := hpair i j hij 1 0
    have huu : u i ≠ u j := hpair i j hij 0 0
    have hvv : v i ≠ v j := hpair i j hij 1 1
    have hb : ⁅Z i, Z j⁆ = 0 := by
      apply hDi
      rw [D.map_lie, hZ, hZ, map_zero]
      simp [Ring.lie_def, sub_mul, mul_sub, huv₁, huv₂, huu, hvv, Ne.symm huv₁,
        Ne.symm huv₂, Ne.symm huu, Ne.symm hvv]
    rw [oneParameter_eq_lieGroupExp (hs i) (h₀ i) (hm i) s,
      oneParameter_eq_lieGroupExp (hs j) (h₀ j) (hm j) t]
    change Commute (lieGroupExp (I := I) (s • Z i)) (lieGroupExp (I := I) (t • Z j))
    apply commute_lieGroupExp_of_lie_eq_zero_of_faithful q.toHomUnits hq hqi
    rw [smul_lie, lie_smul, hb, smul_zero, smul_zero]
  exact periodic_iSup_jointBoundedIntegerWeights_eq_top hV ρ hρ γ hs h₀ hm hp hc
    (fun i ↦ (typeA_planeGenerator_level_iff D hDi hD Y (Z i) a b (u i) (v i)
      hab (huv i) hY (hZ i) hV ρ hρ 2).mp hl)

end WeightDecomposition

end Spectrum

end Compact

end Langlands.RealCoveringGroups
