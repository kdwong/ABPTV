import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import Mathlib.Algebra.Lie.Classical

/-! # The compact orthogonal Lie algebra in type A -/

noncomputable section

open Matrix Module LieAlgebra
open scoped BigOperators Matrix.Norms.Operator Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "X[" i "," j "]" => (Matrix.single i j 1 - Matrix.single j i 1)

omit [Fintype ι] in
private theorem skew_eq_sum {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Fintype ι]
    (A : Matrix ι ι 𝕜) (hA : Aᵀ = -A) :
    A = (2 : 𝕜)⁻¹ • ∑ i, ∑ j, A i j • X[i,j] := by
  have hsum : (∑ i, ∑ j, A i j • X[i,j]) = A - Aᵀ := by
    rw [show (∑ i, ∑ j, A i j • X[i,j]) =
        (∑ i, ∑ j, Matrix.single i j (A i j)) - (∑ i, ∑ j, Matrix.single j i (A i j)) by
      simp only [smul_sub, Matrix.smul_single, smul_eq_mul, mul_one, Finset.sum_sub_distrib]]
    congr 1
    · exact Matrix.matrix_eq_sum_single A |>.symm
    · rw [Finset.sum_comm]
      exact (Matrix.matrix_eq_sum_single Aᵀ).symm
  rw [hsum, hA, sub_neg_eq_add, ← two_smul 𝕜 A, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]

/-- A real Lie subalgebra of matrices containing the skew generators
of consecutive coordinate planes contains every skew matrix unit difference.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem skewSingle_mem_of_consecutive {n : ℕ} (L : LieSubalgebra ℝ (Matrix (Fin (n+1)) (Fin (n+1)) ℝ))
    (hL : ∀ i : Fin n, X[i.castSucc,i.succ] ∈ L) (i j : Fin (n+1)) : X[i,j] ∈ L := by
  have hup (d : ℕ) : ∀ a b : Fin (n+1), b.val = a.val + d → X[a,b] ∈ L := by
    induction d with
    | zero =>
      intro a b h
      have he : b = a := Fin.ext (by omega)
      subst b
      simp
    | succ d ih =>
      intro a b h
      let c : Fin n := ⟨a.val, by omega⟩
      have ha : c.castSucc = a := Fin.ext rfl
      have hc : (c.succ : Fin (n+1)).val = a.val + 1 := rfl
      have h₁ := hL c
      rw [ha] at h₁
      by_cases hd : d = 0
      · have he : b = c.succ := Fin.ext (by omega)
        rwa [he]
      · have h₂ := ih c.succ b (by omega)
        have hne₁ : a ≠ c.succ := fun e ↦ by have := congrArg Fin.val e; omega
        have hne₂ : c.succ ≠ b := fun e ↦ by have := congrArg Fin.val e; omega
        have hne₃ : a ≠ b := fun e ↦ by have := congrArg Fin.val e; omega
        rw [← skewSingle_chain_bracket a c.succ b hne₁ hne₂ hne₃]
        exact L.lie_mem h₁ h₂
  by_cases h : i.val ≤ j.val
  · exact hup (j.val - i.val) i j (by omega)
  · have hmem := L.neg_mem (hup (i.val - j.val) j i (by omega))
    rwa [neg_sub] at hmem

end Matrices

section Compact

variable {ι E H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup ι)] [T2Space ↥(specialLinearOrthogonalSubgroup ι)]

local notation "K" => specialLinearOrthogonalSubgroup ι
local notation "𝔨" => GroupLieAlgebra I K
local notation "R" => Matrix ι ι ℝ

local instance typeACompactLieAlgebraRegularity : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- The matrix differential of the compact group is skew-symmetric.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem typeA_compactMatrixLieDifferential_skew
    (D : 𝔨 →ₗ⁅ℝ⁆ R)
    (hD : ∀ (γ : ℝ → K) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1) (p q : ι),
      HasDerivAt (fun t ↦ (γ t).val.val p q) (D (rootCompactGenerator γ h₀) p q) 0)
    (X : 𝔨) : (D X)ᵀ = -D X := by
  let γ (t : ℝ) : K := lieGroupExp (I := I) (t • X)
  have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := contMDiff_lieGroupExp_smul X
  have h₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hX : rootCompactGenerator γ h₀ = X := mfderiv_lieGroupExp_smul_zero X
  have hinv (g : K) : (g⁻¹ : K).val.val = g.val.valᵀ := by
    let e := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := ι)
    let h := e.symm g
    have hm : h.val = g.val.val := congrArg (fun u : K ↦ u.val.val) (e.apply_symm_apply g)
    have hg : g.val.val * g.val.valᵀ = 1 := by
      rw [← hm]
      exact (Matrix.mem_orthogonalGroup_iff _ _).mp
        (Matrix.mem_specialOrthogonalGroup_iff.mp h.property).1
    have hm' : g.val.val * (g⁻¹ : K).val.val = 1 := by
      change (g * g⁻¹ : K).val.val = 1
      rw [mul_inv_cancel]
      rfl
    calc
      (g⁻¹ : K).val.val = g.val.val⁻¹ := (Matrix.inv_eq_right_inv hm').symm
      _ = g.val.valᵀ := Matrix.inv_eq_right_inv hg
  ext i j
  have h₁ := hD γ hs h₀ i j
  have h₂ := hD γ hs h₀ j i
  rw [hX] at h₁ h₂
  have hn : HasDerivAt (fun t : ℝ ↦ (γ (-t)).val.val i j) (-(D X i j)) 0 := by
    have h := h₁.scomp_of_eq (x := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).neg) (by simp)
    rw [neg_smul, one_smul] at h
    exact h
  have he : (fun t : ℝ ↦ (γ (-t)).val.val i j) = fun t ↦ (γ t).val.val j i := by
    funext t
    have ht : γ (-t) = (γ t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      change lieGroupExp (I := I) ((-t) • X) * lieGroupExp (I := I) (t • X) = 1
      rw [← lieGroupExp_smul_add, neg_add_cancel, zero_smul, lieGroupExp_zero]
    rw [ht, hinv]
    rfl
  rw [he] at hn
  exact h₂.unique hn

end Compact

section Chain

variable {n : ℕ} {β E H : Type*} [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup (Fin (n + 1)))]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup (Fin (n + 1)))]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup (Fin (n + 1)))]
  [T2Space ↥(specialLinearOrthogonalSubgroup (Fin (n + 1)))]

local notation "J" => Fin (n + 1)
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "𝔨" => GroupLieAlgebra I K
local notation "R" => Matrix J J ℝ
local notation "X[" i "," j "]" => (Matrix.single i j 1 - Matrix.single j i 1)

local instance typeACompactLieChainRegularity : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The actual compact Lie algebra is the orthogonal matrix Lie algebra
when the consecutive coordinate-plane curves are smooth. The comparison
sends their tangent vectors to the corresponding skew matrix generators.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_typeA_compactLieEquiv_so
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val p q))
    (e : Fin n → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = i.castSucc) (he₁ : ∀ i, e i (.inl 1) = i.succ)
    (γ : Fin n → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h₀ : ∀ i, γ i 0 = 1)
    (hγ : ∀ i t, (γ i t).val = specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation (e i) t)) :
    ∃ D : 𝔨 ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so J ℝ,
      (∀ i, (D (rootCompactGenerator (γ i) (h₀ i)) : R) = X[i.castSucc,i.succ]) ∧
      ∀ (η : ℝ → K) (_hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (h : η 0 = 1) (p q : J),
        HasDerivAt (fun t ↦ (η t).val.val p q) ((D (rootCompactGenerator η h) : R) p q) 0 := by
  obtain ⟨D, hDi, hD⟩ := exists_typeA_compactMatrixLieDifferential hEntry
  have hmem (Y : 𝔨) : D Y ∈ LieAlgebra.Orthogonal.so J ℝ :=
    (LieAlgebra.Orthogonal.mem_so J ℝ (D Y)).mpr (typeA_compactMatrixLieDifferential_skew D hD Y)
  have hp (i : Fin n) : D (rootCompactGenerator (γ i) (h₀ i)) = X[i.castSucc,i.succ] := by
    rw [typeA_compactMatrixLieDifferential_plane D (e i) (γ i) (h₀ i)
      (hD (γ i) (hs i) (h₀ i)) (hγ i), he₀, he₁]
  let F : 𝔨 →ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so J ℝ :=
    { D.toLinearMap.codRestrict _ hmem with
      map_lie' := fun {x y} ↦ Subtype.ext (D.map_lie x y) }
  have hsurj : Function.Surjective F := by
    intro Y
    have hgen (i j : J) : X[i,j] ∈ D.range :=
      skewSingle_mem_of_consecutive D.range (fun i ↦ ⟨_, hp i⟩) i j
    have hY : (Y : R) ∈ D.range := by
      have hskew := (LieAlgebra.Orthogonal.mem_so J ℝ (Y : R)).mp Y.property
      have hsum := skew_eq_sum (Y : R) hskew
      rw [hsum]
      exact D.range.toSubmodule.smul_mem _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.sum_mem _ fun j _ ↦ D.range.toSubmodule.smul_mem _ (hgen i j))
    obtain ⟨Y', hY'⟩ := hY
    exact ⟨Y', Subtype.ext hY'⟩
  let d := LieEquiv.ofBijective F ⟨fun _ _ h ↦ hDi (congrArg Subtype.val h), hsurj⟩
  exact ⟨d, hp, hD⟩

end Chain

section Complexification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "R" => Matrix ι ι ℝ
local notation "C" => Matrix ι ι ℂ
local notation "SR" => LieAlgebra.Orthogonal.so ι ℝ
local notation "SC" => LieAlgebra.Orthogonal.so ι ℂ

private def realMatrixCast : R →ₗ⁅ℝ⁆ C :=
  { Complex.ofRealAm.toLinearMap.mapMatrix with
    map_lie' := fun {X Y} ↦ by
      change (Complex.ofRealHom.mapMatrix) ⁅X, Y⁆ =
        ⁅Complex.ofRealHom.mapMatrix X, Complex.ofRealHom.mapMatrix Y⁆
      simp only [Ring.lie_def, map_sub, map_mul] }

private def complexifySkew : (ℂ ⊗[ℝ] ↥SR) →ₗ⁅ℂ⁆ C where
  toLinearMap := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (↥SR →ₗ[ℝ] C)).flip (realMatrixCast.comp (SR).incl).toLinearMap)
  map_lie' {x y} := by
    let f : (ℂ ⊗[ℝ] ↥SR) →ₗ[ℂ] C := TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul ℂ (↥SR →ₗ[ℝ] C)).flip (realMatrixCast.comp (SR).incl).toLinearMap)
    have hf (a : ℂ) (X : SR) : f (a ⊗ₜ[ℝ] X) = a • realMatrixCast X.val := by
      simp [f]
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    induction x using TensorProduct.induction_on with
    | zero => rw [zero_lie, map_zero, zero_lie]
    | tmul a X =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (a ⊗ₜ[ℝ] X), map_zero, lie_zero]
      | tmul b Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, hf, hf, hf, smul_lie, lie_smul, smul_smul]
        congr 1
        exact realMatrixCast.map_lie X.val Y.val
      | add y z hy hz => rw [lie_add (a ⊗ₜ[ℝ] X) y z, map_add, map_add, lie_add, hy, hz]
    | add x z hx hz => rw [add_lie, map_add, map_add, add_lie, hx, hz]

private theorem complexifySkew_tmul (a : ℂ) (X : SR) :
    complexifySkew (a ⊗ₜ[ℝ] X) = a • realMatrixCast X.val := by
  change (TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (↥SR →ₗ[ℝ] C)).flip (realMatrixCast.comp (SR).incl).toLinearMap))
      (a ⊗ₜ[ℝ] X) = _
  simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Scalar extension identifies the real and complex skew-symmetric matrix
Lie algebras. On a simple tensor the comparison is entrywise scalar extension.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_complexification_orthogonal_so_equiv :
    ∃ e : (ℂ ⊗[ℝ] ↥SR) ≃ₗ⁅ℂ⁆ SC,
      ∀ (a : ℂ) (X : SR) (i j : ι), (e (a ⊗ₜ[ℝ] X) : C) i j = a * X.val i j := by
  have hr (X : SR) : (realMatrixCast X.val : C)ᵀ = -realMatrixCast X.val := by
    have hs := (LieAlgebra.Orthogonal.mem_so ι ℝ X.val).mp X.property
    ext i j
    change (X.val j i : ℂ) = -(X.val i j : ℂ)
    exact_mod_cast congrArg (fun A : R ↦ A i j) hs
  have hmem (x : ℂ ⊗[ℝ] ↥SR) : complexifySkew x ∈ SC := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact (SC).zero_mem
    | tmul a X =>
      rw [complexifySkew_tmul]
      exact (SC).toSubmodule.smul_mem _ ((LieAlgebra.Orthogonal.mem_so ι ℂ _).mpr (hr X))
    | add x y hx hy => rw [map_add]; exact (SC).add_mem hx hy
  let F : (ℂ ⊗[ℝ] ↥SR) →ₗ⁅ℂ⁆ SC :=
    { complexifySkew.toLinearMap.codRestrict _ hmem with
      map_lie' := fun {x y} ↦ Subtype.ext (complexifySkew.map_lie x y) }
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    let A := complexificationPart Complex.reLm x
    let B := complexificationPart Complex.imLm x
    have hx' : complexifySkew x = (0 : C) := congrArg Subtype.val hx
    rw [complexification_eq_parts x, map_add, complexifySkew_tmul, complexifySkew_tmul,
      one_smul] at hx'
    have hentry (i j : ι) : (A.val i j : ℂ) + Complex.I * (B.val i j : ℂ) = 0 :=
      congrArg (fun M : C ↦ M i j) hx'
    have hA : A = 0 := by
      apply Subtype.ext
      ext i j
      simpa using congrArg Complex.re (hentry i j)
    have hB : B = 0 := by
      apply Subtype.ext
      ext i j
      simpa using congrArg Complex.im (hentry i j)
    rw [complexification_eq_parts x, show complexificationPart Complex.reLm x = 0 from hA,
      show complexificationPart Complex.imLm x = 0 from hB, TensorProduct.tmul_zero,
      TensorProduct.tmul_zero, add_zero]
  have hsurj : Function.Surjective F := by
    intro Y
    have hY := (LieAlgebra.Orthogonal.mem_so ι ℂ Y.val).mp Y.property
    let A : SR := ⟨Y.val.map Complex.re, (LieAlgebra.Orthogonal.mem_so ι ℝ _).mpr (by
      ext i j
      simpa using congrArg (fun M : C ↦ (M i j).re) hY)⟩
    let B : SR := ⟨Y.val.map Complex.im, (LieAlgebra.Orthogonal.mem_so ι ℝ _).mpr (by
      ext i j
      simpa using congrArg (fun M : C ↦ (M i j).im) hY)⟩
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] A + Complex.I ⊗ₜ[ℝ] B, Subtype.ext ?_⟩
    change complexifySkew _ = Y.val
    rw [map_add, complexifySkew_tmul, complexifySkew_tmul, one_smul]
    ext i j
    change ((Y.val i j).re : ℂ) + Complex.I * ((Y.val i j).im : ℂ) = Y.val i j
    rw [mul_comm, Complex.re_add_im]
  refine ⟨LieEquiv.ofBijective F ⟨hinj, hsurj⟩, fun a X i j ↦ ?_⟩
  change complexifySkew (a ⊗ₜ[ℝ] X) i j = _
  rw [complexifySkew_tmul]
  rfl

end Complexification

section TransportedComplexification

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [LieRing V] [LieAlgebra ℝ V]

/-- A real Lie equivalence with the skew matrices induces the complex
Lie equivalence given by scalar extension on each matrix entry.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_complexification_orthogonal_so_equiv_of_lieEquiv
    (d : V ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so ι ℝ) :
    ∃ e : (ℂ ⊗[ℝ] V) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so ι ℂ,
      ∀ (a : ℂ) (X : V) (i j : ι),
        (e (a ⊗ₜ[ℝ] X) : Matrix ι ι ℂ) i j = a * (d X).val i j := by
  obtain ⟨e, he⟩ := exists_complexification_orthogonal_so_equiv (ι := ι)
  let D : (ℂ ⊗[ℝ] V) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] ↥(LieAlgebra.Orthogonal.so ι ℝ)) :=
    { d.toLinearEquiv.baseChange ℝ ℂ V (LieAlgebra.Orthogonal.so ι ℝ) with
      map_lie' := fun {X Y} ↦ by
        let f := d.toLinearMap.baseChange ℂ
        change f ⁅X, Y⁆ = ⁅f X, f Y⁆
        induction X using TensorProduct.induction_on with
        | zero => rw [zero_lie, map_zero, zero_lie]
        | tmul a x =>
          induction Y using TensorProduct.induction_on with
          | zero => rw [lie_zero (a ⊗ₜ[ℝ] x), map_zero, lie_zero]
          | tmul b y => simp [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul, f]
          | add y z hy hz => rw [lie_add (a ⊗ₜ[ℝ] x) y z, map_add, map_add, lie_add, hy, hz]
        | add x z hx hz => rw [add_lie, map_add, map_add, add_lie, hx, hz] }
  exact ⟨D.trans e, fun a X i j ↦ he a (d X) i j⟩

end TransportedComplexification

section ActualComplexification

variable {ι E H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup ι)]

local notation "K" => specialLinearOrthogonalSubgroup ι
local notation "𝔨" => GroupLieAlgebra I K

local instance typeAComplexificationRegularity : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- A real compact orthogonal Lie comparison extends to the complex Lie
algebra and retains its entrywise formula on each simple tensor.

Blueprint: unitary_shimura.type_a_compact_lie_algebra
-/
theorem exists_typeA_complexificationEquiv_so (d : 𝔨 ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so ι ℝ) :
    ∃ e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so ι ℂ,
      ∀ (a : ℂ) (X : 𝔨) (i j : ι),
        (e (a ⊗ₜ[ℝ] X) : Matrix ι ι ℂ) i j = a * (d X).val i j :=
  exists_complexification_orthogonal_so_equiv_of_lieEquiv d

end ActualComplexification

end Langlands.RealCoveringGroups
