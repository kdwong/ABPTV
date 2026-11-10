import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanRootReality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFixedCartan
import Mathlib.Analysis.Real.Sqrt

/-!
# Normalized triples for roots of the compact Lie algebra

Home node: unitary_shimura.compact_root_triple.
The negative invariant form on the actual compact algebra supplies conjugate
root vectors, a nonzero bracket, and positive real normalization. The compact
algebra is not required to have nondegenerate intrinsic Killing form.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {U : Type*} [LieRing U] [LieAlgebra ℝ U]

private theorem baseChange_lieInvariant
    (B : LinearMap.BilinForm ℝ U) (hi : B.lieInvariant U) :
    (B.baseChange ℂ).lieInvariant (ℂ ⊗[ℝ] U) := by
  intro x y z
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d Y =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul e Z =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul,
          LinearMap.BilinForm.baseChange_tmul, hi X Y Z,
          Algebra.smul_def, Complex.coe_algebraMap, Complex.ofReal_neg]
        ring
      | add z w hz hw => simp only [lie_add, map_add, hz, hw]; abel
    | add y z hy hz =>
      simp only [lie_add, map_add, LinearMap.add_apply, hy, hz]; abel
  | add x y hx hy =>
    simp only [add_lie, map_add, LinearMap.add_apply, hx, hy]; abel

/-- A negative invariant real form normalizes every ordinary compact root
to a conjugate rank-one triple and a positive coroot-pairing identity.

Blueprint: unitary_shimura.compact_root_triple
-/
theorem exists_normalized_compact_root_triple [FiniteDimensional ℝ U]
    (B : LinearMap.BilinForm ℝ U) (hs : B.IsSymm)
    (hn : ∀ X ≠ 0, B X X < 0) (hinv : B.lieInvariant U)
    (a : LieSubalgebra ℝ U) [(complexifiedLieSubalgebra a).IsCartanSubalgebra]
    (hroot : ∀ χ : complexifiedLieSubalgebra a → ℂ,
      rootSpace (complexifiedLieSubalgebra a) χ = weightSpace (ℂ ⊗[ℝ] U) χ)
    (β : (complexifiedLieSubalgebra a).root) :
    ∃ (u v Z : U) (H : complexifiedLieSubalgebra a),
      (H : ℂ ⊗[ℝ] U) = Complex.I ⊗ₜ[ℝ] Z ∧
      IsSl2Triple (H : ℂ ⊗[ℝ] U)
        ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v)
        (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v) ∧
      ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) ∈
        rootSpace (complexifiedLieSubalgebra a) (β.1 : _ → ℂ) ∧
      (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v) ∈
        rootSpace (complexifiedLieSubalgebra a) (-(β.1 : _ → ℂ)) ∧
      β.1 H = 2 ∧ ∃ s : ℝ, 0 < s ∧ ∀ X : complexifiedLieSubalgebra a,
        B.baseChange ℂ (X : ℂ ⊗[ℝ] U) (H : ℂ ⊗[ℝ] U) = (s : ℂ) * β.1 X := by
  let C := ℂ ⊗[ℝ] U
  let A := complexifiedLieSubalgebra a
  let Bc := B.baseChange ℂ
  have hiC : Bc.lieInvariant C := baseChange_lieInvariant B hinv
  have hInv (x y z : C) : Bc ⁅x, y⁆ z = Bc x ⁅y, z⁆ := by
    have h := hiC y x z
    rw [← lie_skew y x, map_neg, LinearMap.neg_apply] at h
    exact neg_inj.mp h
  have hβ : β.1.IsNonZero := A.isNonZero_coe_root β
  obtain ⟨e, he, he0⟩ := β.1.exists_ne_zero
  have heW : e ∈ weightSpace C (β.1 : A → ℂ) := by
    rw [← hroot]
    exact he
  let u := complexificationPart Complex.reLm e
  let v := complexificationPart Complex.imLm e
  have heParts : e = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := complexification_eq_parts e
  let f := -((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v
  have hImag (t : a) (ht : (1 : ℂ) ⊗ₜ[ℝ] (t : U) ∈ A) :
      (β.1 ⟨_, ht⟩).re = 0 :=
    re_weight_on_real_cartan_eq_zero B hs hn hinv a β.1.toLinear e he0 heW t ht
  have hf : f ∈ rootSpace A (-(β.1 : A → ℂ)) := by
    rw [hroot]
    have hbar := conjugate_parts_mem_opposite_weightSpace a β.1.toLinear hImag u v
      (heParts ▸ heW)
    have hfeq : f = -((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) := by dsimp only [f]; abel
    rw [hfeq]
    exact (weightSpace C _).neg_mem hbar
  have hnonneg (x : U) : 0 ≤ -B x x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (neg_pos.mpr (hn x hx)).le
  let S := -B u u + -B v v
  have hS : 0 < S := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        apply he0
        simp [heParts, hu, hv]
      exact add_pos_of_nonneg_of_pos (hnonneg u) (neg_pos.mpr (hn v hv))
    · exact add_pos_of_pos_of_nonneg (neg_pos.mpr (hn u hu)) (hnonneg v)
  have hefForm : Bc e f = (S : ℂ) := by
    have hfeq : f = -((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) := by dsimp only [f]; abel
    have hbarForm : Bc e ((1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v) =
        ((B u u + B v v : ℝ) : ℂ) := by
      rw [heParts]
      have hform (x y : U) (c d : ℂ) : Bc (c ⊗ₜ[ℝ] x) (d ⊗ₜ[ℝ] y) =
          B x y • (c * d) := LinearMap.BilinForm.baseChange_tmul B c x d y
      simp only [map_add, LinearMap.add_apply, map_sub]
      rw [hform u u 1 1, hform v u Complex.I 1, hform u v 1 Complex.I,
        hform v v Complex.I Complex.I, Complex.I_mul_I, hs.eq v u]
      simp only [Algebra.smul_def, Complex.coe_algebraMap, Complex.ofReal_add, mul_one]
      ring
    rw [hfeq, map_neg, hbarForm]
    simp only [S, Complex.ofReal_add, Complex.ofReal_neg, neg_add_rev]
    abel
  let Z := ⁅u, v⁆ - ⁅v, u⁆
  have hefZ : ⁅e, f⁆ = Complex.I ⊗ₜ[ℝ] Z := by
    rw [heParts]
    dsimp only [f, Z]
    simp only [lie_add, add_lie, lie_neg, LieAlgebra.ExtendScalars.bracket_tmul,
      mul_one, one_mul, lie_self, TensorProduct.tmul_sub]
    abel
  have hdMem : ⁅e, f⁆ ∈ A := by
    have h := lie_mem_genWeightSpace_of_mem_genWeightSpace he hf
    simp only [add_neg_cancel] at h
    change ⁅e, f⁆ ∈ rootSpace A (0 : A → ℂ) at h
    rw [rootSpace_zero_eq] at h
    exact h
  let D : A := ⟨⁅e, f⁆, hdMem⟩
  have hpair (X : A) : Bc (D : C) (X : C) = β.1 X * (S : ℂ) := by
    change Bc ⁅e, f⁆ (X : C) = _
    rw [hInv]
    have hXf := (mem_weightSpace _ _).mp (hroot (-(β.1 : A → ℂ)) ▸ hf) X
    change ⁅(X : C), f⁆ = (-β.1 X) • f at hXf
    have hfX : ⁅f, (X : C)⁆ = β.1 X • f := by
      rw [← lie_skew, hXf, neg_smul, neg_neg]
    rw [hfX, map_smul, hefForm, smul_eq_mul]
  have hD0 : (D : C) ≠ 0 := by
    intro hz
    apply hβ
    change (β.1 : A → ℂ) = 0
    funext X
    have hh := hpair X
    rw [hz, map_zero, LinearMap.zero_apply] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (by exact_mod_cast hS.ne')
  have hZ0 : Z ≠ 0 := by
    intro hz
    apply hD0
    change ⁅e, f⁆ = 0
    simp [hefZ, hz]
  have hpos : 0 < -B Z Z := neg_pos.mpr (hn Z hZ0)
  have hDForm : Bc (D : C) (D : C) = ((-B Z Z : ℝ) : ℂ) := by
    change Bc ⁅e, f⁆ ⁅e, f⁆ = _
    rw [hefZ, LinearMap.BilinForm.baseChange_tmul, Complex.I_mul_I]
    simp [Algebra.smul_def]
  let q := (-B Z Z) / S
  have hq : 0 < q := div_pos hpos hS
  have hDq : β.1 D = (q : ℂ) := by
    have hh := hpair D
    rw [hDForm] at hh
    have hnS : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    push_cast [q]
    exact (eq_div_iff hnS).mpr (by simpa using hh.symm)
  let r := Real.sqrt (2 / q)
  have hr : r * r * q = 2 := by
    rw [← pow_two, Real.sq_sqrt (by positivity : 0 ≤ 2 / q), div_mul_cancel₀ _ hq.ne']
  have hrpos : 0 < r := Real.sqrt_pos.mpr (div_pos (by norm_num) hq)
  let e' := (r : ℂ) • e
  let f' := (r : ℂ) • f
  let Z' := (r * r) • Z
  let D' : A := ((r : ℂ) * (r : ℂ)) • D
  have hE' : e' = (1 : ℂ) ⊗ₜ[ℝ] (r • u) + Complex.I ⊗ₜ[ℝ] (r • v) := by
    rw [show e' = (r : ℂ) • e from rfl, heParts, smul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  have hF' : f' = -((1 : ℂ) ⊗ₜ[ℝ] (r • u)) + Complex.I ⊗ₜ[ℝ] (r • v) := by
    dsimp only [f', f]
    rw [smul_add, smul_neg, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  have hbr : ⁅e', f'⁆ = (D' : C) := by
    change ⁅(r : ℂ) • e, (r : ℂ) • f⁆ = ((r : ℂ) * (r : ℂ)) • ⁅e, f⁆
    rw [smul_lie (r : ℂ) e ((r : ℂ) • f), lie_smul (r : ℂ) e f, smul_smul]
  have hDZ : (D' : C) = Complex.I ⊗ₜ[ℝ] Z' := by
    change ((r : ℂ) * (r : ℂ)) • ⁅e, f⁆ = _
    rw [hefZ, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have hrI : (r * r : ℝ) • Complex.I = ((r : ℂ) * (r : ℂ)) • Complex.I := by
      change ((r * r : ℝ) : ℂ) * Complex.I = _
      rw [Complex.ofReal_mul]
      rfl
    rw [TensorProduct.smul_tmul' (r * r : ℝ) Complex.I Z, hrI]
  have hvalue : β.1 D' = 2 := by
    change (β.1 : A →ₗ[ℂ] ℂ) (((r : ℂ) * (r : ℂ)) • D) = 2
    rw [map_smul, Weight.toLinear_apply, hDq, smul_eq_mul]
    exact_mod_cast hr
  have he' : e' ∈ rootSpace A (β.1 : A → ℂ) := (rootSpace A _).smul_mem _ he
  have hf' : f' ∈ rootSpace A (-(β.1 : A → ℂ)) := (rootSpace A _).smul_mem _ hf
  have ht : IsSl2Triple (D' : C) e' f' := by
    refine ⟨?_, hbr, ?_, ?_⟩
    · intro hz
      have hh : D' = 0 := Subtype.ext hz
      rw [hh] at hvalue
      simp at hvalue
    · have h := (mem_weightSpace _ _).mp (hroot (β.1 : A → ℂ) ▸ he') D'
      change ⁅(D' : C), e'⁆ = β.1 D' • e' at h
      rw [hvalue, two_smul] at h
      simpa [two_nsmul] using h
    · have h := (mem_weightSpace _ _).mp (hroot (-(β.1 : A → ℂ)) ▸ hf') D'
      change ⁅(D' : C), f'⁆ = (-β.1 D') • f' at h
      rw [hvalue, neg_smul, two_smul] at h
      simpa [two_nsmul] using h
  refine ⟨r • u, r • v, Z', D', hDZ, hE' ▸ hF' ▸ ht,
    hE' ▸ he', hF' ▸ hf', hvalue, r * r * S, mul_pos (mul_pos hrpos hrpos) hS, ?_⟩
  intro X
  have hsymm : Bc.IsSymm := LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℂ (LinearMap.BilinForm.isSymm_iff.mp hs))
  rw [hsymm.eq (X : C) (D' : C)]
  change Bc (((r : ℂ) * (r : ℂ)) • (D : C)) (X : C) = _
  rw [map_smul, LinearMap.smul_apply, hpair, smul_eq_mul]
  push_cast
  ring

/-- The original injective map onto the Cartan-involution fixed algebra
constructs the compact root triples and their positive pairing from the
actual ambient Killing pullback and actual inverse-image Cartan.

Blueprint: unitary_shimura.compact_root_triple
-/
theorem exists_normalized_compact_root_triple_of_fixed_range [FiniteDimensional ℝ U]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b) :
    let A := complexifiedLieSubalgebra (b.comap d)
    let : A.IsCartanSubalgebra :=
      let : (b.comap d).IsCartanSubalgebra :=
        isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
      isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
    let B : LinearMap.BilinForm ℝ U :=
      (killingForm ℝ L).compl₁₂ d.toLinearMap d.toLinearMap
    ∀ β : A.root, ∃ (u v Z : U) (H : A),
      (H : ℂ ⊗[ℝ] U) = Complex.I ⊗ₜ[ℝ] Z ∧
      IsSl2Triple (H : ℂ ⊗[ℝ] U)
        ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v)
        (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v) ∧
      ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) ∈ rootSpace A (β.1 : A → ℂ) ∧
      (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v) ∈ rootSpace A (-(β.1 : A → ℂ)) ∧
      β.1 H = 2 ∧ ∃ s : ℝ, 0 < s ∧ ∀ X : A,
        B.baseChange ℂ (X : ℂ ⊗[ℝ] U) (H : ℂ ⊗[ℝ] U) = (s : ℂ) * β.1 X := by
  dsimp only
  let : (b.comap d).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_fixed_range θ hθ d hd hr b hcent
  let : (complexifiedLieSubalgebra (b.comap d)).IsCartanSubalgebra :=
    isCartanSubalgebra_complexifiedLieSubalgebra (b.comap d)
  let B : LinearMap.BilinForm ℝ U :=
    (killingForm ℝ L).compl₁₂ d.toLinearMap d.toLinearMap
  have hfix (x : U) : θ (d x) = d x := by
    apply (mem_fixedLieSubalgebra θ (d x)).mp
    change d x ∈ (fixedLieSubalgebra θ).toSubmodule
    rw [← hr]
    exact ⟨x, rfl⟩
  have hs : B.IsSymm := ⟨fun x y ↦ LieModule.traceForm_comm ℝ L L (d x) (d y)⟩
  have hn (x : U) (hx : x ≠ 0) : B x x < 0 :=
    hθ.killingForm_neg ((mem_fixedLieSubalgebra θ (d x)).mpr (hfix x))
      (fun he ↦ hx (hd (he.trans d.map_zero.symm)))
  have hi : B.lieInvariant U := by
    intro x y z
    change killingForm ℝ L (d ⁅x, y⁆) (d z) = -killingForm ℝ L (d y) (d ⁅x, z⁆)
    rw [d.map_lie, d.map_lie]
    exact LieModule.traceForm_apply_lie_apply' ℝ L L _ _ _
  exact fun β ↦ exists_normalized_compact_root_triple B hs hn hi (b.comap d)
    (rootSpace_complexified_comap_eq_weightSpace d hd b) β

end Langlands.RealCoveringGroups
