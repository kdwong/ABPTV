import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Cayley conjugation in the normalized rank-one Lie algebra -/

namespace Langlands.RealCoveringGroups

section Ambient

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℚ L] [IsScalarTower ℚ ℂ L]

private theorem lieDerivation_exp_apply_of_cube_eq_zero (D : LieDerivation ℂ L L)
    (hn : IsNilpotent D.toLinearMap) (x : L) (hx : (D.toLinearMap ^ 3) x = 0) :
    D.exp hn x = x + D x + (1 / 2 : ℂ) • D (D x) := by
  let n := hn.choose
  have hn' : D.toLinearMap ^ n = 0 := hn.choose_spec
  let k := max 3 n
  have hk : D.toLinearMap ^ k = 0 := pow_eq_zero_of_le (le_max_right 3 n) hn'
  rw [LieDerivation.exp_map_apply, IsNilpotent.exp_eq_sum hk, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  have hs : (∑ j ∈ Finset.range k, (j.factorial : ℚ)⁻¹ • (D.toLinearMap ^ j) x) =
      ∑ j ∈ Finset.range 3, (j.factorial : ℚ)⁻¹ • (D.toLinearMap ^ j) x := by
    symm
    apply Finset.sum_subset (Finset.range_mono (le_max_left 3 n))
    intro j _ hj
    rw [Module.End.pow_map_zero_of_le (Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h))) hx,
      smul_zero]
  rw [hs]
  norm_num [Finset.sum_range_succ, pow_two, Module.End.mul_apply, ← Rat.cast_smul_eq_qsmul ℂ]

set_option backward.isDefEq.respectTransparency false in
/-- A complex rank-one triple with nilpotent root derivations has a Cayley
automorphism of the ambient Lie algebra. It sends the diagonal element
to the imaginary compact generator, sends the upper root vector to
`X + iH + Y`, and fixes the centralizer of the two root vectors pointwise.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_lieEquiv_cayley_of_sl2Triple (X Y H : L)
    (hX : IsNilpotent (LieAlgebra.ad ℂ L X)) (hY : IsNilpotent (LieAlgebra.ad ℂ L Y))
    (hHX : ⁅H, X⁆ = (2 : ℂ) • X) (hHY : ⁅H, Y⁆ = (-2 : ℂ) • Y) (hXY : ⁅X, Y⁆ = H) :
    ∃ c : L ≃ₗ⁅ℂ⁆ L, c H = Complex.I • (X - Y) ∧ c X = X + Complex.I • H + Y ∧
      ∀ z : L, ⁅X, z⁆ = 0 → ⁅Y, z⁆ = 0 → c z = z := by
  let D := LieDerivation.inner ℂ L L ((Complex.I / 2) • X)
  let F := LieDerivation.inner ℂ L L (Complex.I • Y)
  have hinner (a : ℂ) (x z : L) : LieDerivation.inner ℂ L L (a • x) z = a • ⁅z, x⁆ := by
    change ⁅z, a • x⁆ = _
    exact lie_smul a z x
  have hnil (a : ℂ) (x : L) (hx : IsNilpotent (LieAlgebra.ad ℂ L x)) :
      IsNilpotent (LieDerivation.inner ℂ L L (a • x)).toLinearMap := by
    have he : (LieDerivation.inner ℂ L L (a • x)).toLinearMap = (-a) • LieAlgebra.ad ℂ L x := by
      ext z
      change LieDerivation.inner ℂ L L (a • x) z = (-a) • ⁅x, z⁆
      rw [hinner, ← lie_skew, smul_neg, neg_smul]
    rw [he]
    exact hx.smul _
  have hD : IsNilpotent D.toLinearMap := hnil _ _ hX
  have hF : IsNilpotent F.toLinearMap := hnil _ _ hY
  have hDH : D H = Complex.I • X := by
    rw [show D H = (Complex.I / 2) • ⁅H, X⁆ from hinner _ _ _, hHX, smul_smul]
    congr 1
    ring
  have hDX : D X = 0 := by
    rw [show D X = (Complex.I / 2) • ⁅X, X⁆ from hinner _ _ _, lie_self, smul_zero]
  have hFH : F H = (-2 * Complex.I) • Y := by
    rw [show F H = Complex.I • ⁅H, Y⁆ from hinner _ _ _, hHY, smul_smul, mul_comm]
  have hFX : F X = Complex.I • H := by
    rw [show F X = Complex.I • ⁅X, Y⁆ from hinner _ _ _, hXY]
  have hFY : F Y = 0 := by
    rw [show F Y = Complex.I • ⁅Y, Y⁆ from hinner _ _ _, lie_self, smul_zero]
  have hD₂ : D (D H) = 0 := by rw [hDH, map_smul, hDX, smul_zero]
  have hF₂H : F (F H) = 0 := by rw [hFH, map_smul, hFY, smul_zero]
  have hF₂X : F (F X) = (2 : ℂ) • Y := by
    rw [hFX, map_smul, hFH, smul_smul, mul_left_comm, Complex.I_mul_I]
    norm_num
  have hD₃ : (D.toLinearMap ^ 3) H = 0 := by
    change D (D (D H)) = 0
    rw [hD₂, map_zero]
  have hF₃H : (F.toLinearMap ^ 3) H = 0 := by
    change F (F (F H)) = 0
    rw [hF₂H, map_zero]
  have hF₃X : (F.toLinearMap ^ 3) X = 0 := by
    change F (F (F X)) = 0
    rw [hF₂X, map_smul, hFY, smul_zero]
  refine ⟨(D.exp hD).trans (F.exp hF), ?_, ?_, ?_⟩
  · change F.exp hF (D.exp hD H) = _
    rw [lieDerivation_exp_apply_of_cube_eq_zero D hD H hD₃, hD₂, hDH, smul_zero, add_zero,
      map_add, map_smul, lieDerivation_exp_apply_of_cube_eq_zero F hF H hF₃H,
      lieDerivation_exp_apply_of_cube_eq_zero F hF X hF₃X, hF₂X, hF₂H, hFH, hFX, smul_zero,
      add_zero, smul_add, smul_add, smul_smul, Complex.I_mul_I, smul_smul]
    module
  · have hD₃X : (D.toLinearMap ^ 3) X = 0 := by
      change D (D (D X)) = 0
      simp [hDX]
    change F.exp hF (D.exp hD X) = _
    rw [lieDerivation_exp_apply_of_cube_eq_zero D hD X hD₃X, hDX, map_zero, smul_zero, add_zero,
      add_zero, lieDerivation_exp_apply_of_cube_eq_zero F hF X hF₃X, hF₂X, hFX]
    module
  · intro z hXz hYz
    have hDz : D z = 0 := by
      rw [show D z = (Complex.I / 2) • ⁅z, X⁆ from hinner _ _ _,
        show ⁅z, X⁆ = -⁅X, z⁆ from (lie_skew z X).symm, hXz, neg_zero, smul_zero]
    have hFz : F z = 0 := by
      rw [show F z = Complex.I • ⁅z, Y⁆ from hinner _ _ _,
        show ⁅z, Y⁆ = -⁅Y, z⁆ from (lie_skew z Y).symm, hYz, neg_zero, smul_zero]
    have hDz₃ : (D.toLinearMap ^ 3) z = 0 := by
      change D (D (D z)) = 0
      simp [hDz]
    have hFz₃ : (F.toLinearMap ^ 3) z = 0 := by
      change F (F (F z)) = 0
      simp [hFz]
    change F.exp hF (D.exp hD z) = z
    simp [lieDerivation_exp_apply_of_cube_eq_zero D hD z hDz₃,
      lieDerivation_exp_apply_of_cube_eq_zero F hF z hFz₃, hDz, hFz]

set_option backward.isDefEq.respectTransparency false in
/-- The Cayley automorphisms of finitely many commuting rank-one subalgebras
give a simultaneous Cayley automorphism. Its action on each triple is the
rank-one action, and it fixes their common centralizer pointwise.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_lieEquiv_cayley_of_commuting_sl2Triples
    {ι : Type*} (S : Finset ι) (H X Y : ι → L)
    (ht : ∀ j ∈ S, IsSl2Triple (H j) (X j) (Y j))
    (hX : ∀ j ∈ S, IsNilpotent (LieAlgebra.ad ℂ L (X j)))
    (hY : ∀ j ∈ S, IsNilpotent (LieAlgebra.ad ℂ L (Y j)))
    (hcomm : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ⁅X i, X j⁆ = 0 ∧ ⁅X i, Y j⁆ = 0 ∧ ⁅Y i, X j⁆ = 0 ∧ ⁅Y i, Y j⁆ = 0) :
    ∃ c : L ≃ₗ⁅ℂ⁆ L,
      (∀ j ∈ S, c (H j) = Complex.I • (X j - Y j) ∧
        c (X j) = X j + Complex.I • H j + Y j) ∧
      (∀ z : L, (∀ j ∈ S, ⁅X j, z⁆ = 0 ∧ ⁅Y j, z⁆ = 0) → c z = z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨LieEquiv.refl, by simp, fun _ _ ↦ rfl⟩
  | @insert i S hi ih =>
    have his : i ∈ insert i S := Finset.mem_insert_self i S
    have hs : ∀ j ∈ S, j ∈ insert i S := fun j hj ↦ Finset.mem_insert_of_mem hj
    obtain ⟨c, hc, hcfix⟩ := ih
      (fun j hj ↦ ht j (hs j hj)) (fun j hj ↦ hX j (hs j hj)) (fun j hj ↦ hY j (hs j hj))
      (fun j hj k hk hne ↦ hcomm j (hs j hj) k (hs k hk) hne)
    have hiTriple := ht i his
    obtain ⟨d, hdH, hdX, hdfix⟩ := exists_lieEquiv_cayley_of_sl2Triple
      (X i) (Y i) (H i) (hX i his) (hY i his) (hiTriple.lie_h_e_smul ℂ)
      (by simpa only [neg_smul] using hiTriple.lie_lie_smul_f ℂ) hiTriple.lie_e_f
    refine ⟨d.trans c, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        have hx : c (X i) = X i := hcfix _ fun j hj ↦ by
          have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
          obtain ⟨hxx, _, hyx, _⟩ := hcomm j (hs j hj) i his hji
          exact ⟨hxx, hyx⟩
        have hy : c (Y i) = Y i := hcfix _ fun j hj ↦ by
          have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
          obtain ⟨_, hxy, _, hyy⟩ := hcomm j (hs j hj) i his hji
          exact ⟨hxy, hyy⟩
        have hh : c (H i) = H i := by
          rw [← hiTriple.lie_e_f, c.map_lie, hx, hy]
        constructor
        · change c (d (H i)) = _
          rw [hdH, map_smul, map_sub, hx, hy]
        · change c (d (X i)) = _
          rw [hdX, map_add, map_add, map_smul, hx, hy, hh]
      · have hij : i ≠ j := fun he ↦ hi (he.symm ▸ hj)
        obtain ⟨hxx, hxy, hyx, hyy⟩ := hcomm i his j (hs j hj) hij
        have hx : d (X j) = X j := hdfix _ hxx hyx
        have hy : d (Y j) = Y j := hdfix _ hxy hyy
        have hh : d (H j) = H j := by
          rw [← (ht j (hs j hj)).lie_e_f, d.map_lie, hx, hy]
        change (c (d (H j)) = _) ∧ (c (d (X j)) = _)
        rw [hh, hx]
        exact hc j hj
    · intro z hz
      obtain ⟨hx, hy⟩ := hz i his
      change c (d z) = z
      rw [hdfix z hx hy]
      exact hcfix z (fun j hj ↦ hz j (hs j hj))

end Ambient

/-- In the complex special linear group of rank one, the diagonal coroot
is conjugate to `i` times the normalized compact generator.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_sl2_cayley_conjugation :
    ∃ c : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (c : Matrix (Fin 2) (Fin 2) ℂ) * sl2H.val.map Complex.ofReal =
        (Complex.I • sl2CompactGenerator.val.map Complex.ofReal) *
          (c : Matrix (Fin 2) (Fin 2) ℂ) := by
  let c : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I / 2; -Complex.I, 1 / 2]
  have hc : c.det = 1 := by
    norm_num [c, Matrix.det_fin_two, div_mul_eq_mul_div, Complex.I_mul_I]
  refine ⟨⟨c, hc⟩, ?_⟩
  change c * sl2H.val.map Complex.ofReal =
    (Complex.I • sl2CompactGenerator.val.map Complex.ofReal) * c
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c, sl2H, sl2CompactGenerator, sl2E, sl2F, Matrix.single,
      Matrix.mul_apply, Fin.sum_univ_two, div_mul_eq_mul_div, Complex.I_mul_I]
  · ring
  · rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]

/-- The rotation in the short-root copy of `𝔰𝔩₂(ℝ)` is conjugate by a
unitary matrix to the diagonal generator of the compact `A₁` in `U(2)`.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_sl2_unitary_conjugation :
    ∃ u : Matrix.unitaryGroup (Fin 2) ℂ,
      (u : Matrix (Fin 2) (Fin 2) ℂ) *
          (-Complex.I • sl2H.val.map Complex.ofReal) =
        sl2CompactGenerator.val.map Complex.ofReal *
          (u : Matrix (Fin 2) (Fin 2) ℂ) := by
  let u : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(1 + Complex.I) / 2, (1 + Complex.I) / 2;
      (1 - Complex.I) / 2, (-1 + Complex.I) / 2]
  have hu : u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  refine ⟨⟨u, hu⟩, ?_⟩
  change u * (-Complex.I • sl2H.val.map Complex.ofReal) =
    sl2CompactGenerator.val.map Complex.ofReal * u
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [u, sl2H, sl2CompactGenerator, sl2E, sl2F, Matrix.single, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

end Langlands.RealCoveringGroups
