import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.ToIntervalMod

/-! The one-parameter description of the connected double cover of
the two-dimensional special orthogonal group. -/

noncomputable section

open Matrix RealCoveringGroup Topology

namespace Langlands.RealCoveringGroups

variable {R : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]

local notation "SO₂" => Matrix.specialOrthogonalGroup (Fin 2) ℝ
local notation "Plane" => (Fin 2 ⊕ Fin (Fintype.card (Fin 2) - 2)) ≃ Fin 2

/-- In dimension two the rotation with either orientation is onto
the special orthogonal group. -/
theorem typeACompactPlaneRotation_fin_two_surjective (e : Plane) :
    Function.Surjective (typeACompactPlaneRotation e) := by
  letI : IsEmpty (Fin (Fintype.card (Fin 2) - 2)) := ⟨fun i ↦ by
    have h : i.val < 0 := by simpa using i.isLt
    omega⟩
  let f : Fin 2 ≃ Fin 2 := (Equiv.sumEmpty (Fin 2) (Fin (Fintype.card (Fin 2) - 2))).symm.trans e
  have hf (i : Fin 2) : f i = e (.inl i) := rfl
  intro g
  let M : Matrix (Fin 2) (Fin 2) ℝ := g.val.submatrix f f
  have hM : M ∈ SO₂ := by
    obtain ⟨ho, hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.property
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
    · have h := (Matrix.mem_orthogonalGroup_iff _ _).mp ho
      rw [show M = g.val.submatrix f f from rfl, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]
    · exact (Matrix.det_submatrix_equiv_self f g.val).trans hd
  obtain ⟨hdiag, hoff, hnorm⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hM
  let z : ℂ := ⟨M 0 0, M 0 1⟩
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (M 0 0 * M 0 0 + M 0 1 * M 0 1) = 1
    rw [← sq, ← sq, hnorm, Real.sqrt_one]
  have hz : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  have hcos : Real.cos z.arg = M 0 0 := by rw [Complex.cos_arg hz, hn, div_one]
  have hsin : Real.sin z.arg = M 0 1 := by rw [Complex.sin_arg, hn, div_one]
  have hmat : (sl2Rotation z.arg).val = M := by
    ext a b
    fin_cases a <;> fin_cases b
    · exact hcos
    · exact hsin
    · exact (congrArg Neg.neg hsin).trans (neg_eq_iff_eq_neg.mpr hoff)
    · exact hcos.trans hdiag
  refine ⟨z.arg, Subtype.ext ?_⟩
  ext i j
  obtain ⟨a, rfl⟩ := f.surjective i
  obtain ⟨b, rfl⟩ := f.surjective j
  rw [typeACompactPlaneRotation_matrix, hf, hf, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, hmat]
  rfl

/-- A parameter at which the two-dimensional matrix rotation
is the identity is an integral multiple of a full turn. -/
theorem typeACompactPlaneRotation_fin_two_kernel (e : Plane) {t : ℝ}
    (h : typeACompactPlaneRotation e t = 1) : ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = t := by
  apply (Real.cos_eq_one_iff t).mp
  have h' := congrArg (fun g : SO₂ ↦ g.val (e (.inl 0)) (e (.inl 0))) h
  simp only [typeACompactPlaneRotation_matrix, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁] at h'
  simpa [sl2Rotation] using h'

/-- The lifted two-dimensional rotation is a quotient parametrization
with fibres given by congruence modulo four pi. A full turn lifts
to the nonidentity scalar. -/
theorem typeACoveredCompactPlaneRotation_fin_two
    [T2Space R] [PreconnectedSpace R] (C : AlgebraicDoubleCover SO₂ R)
    (hp : IsCoveringMap (C.proj : R → SO₂)) (e : Plane) :
    let γ := typeACoveredCompactPlaneRotation (n := 1) C hp e
    IsQuotientMap γ ∧ γ (2 * Real.pi) = C.z ∧
      ∀ s t, γ s = γ t → ∃ k : ℤ, s = t + (k : ℝ) * (4 * Real.pi) := by
  classical
  intro γ
  have h₀ : γ 0 = 1 := typeACoveredCompactPlaneRotation_zero C hp e
  have hadd (s t : ℝ) : γ (s + t) = γ s * γ t := typeACoveredCompactPlaneRotation_add C hp e s t
  have hproj (s : ℝ) : C.proj (γ s) = typeACompactPlaneRotation e s :=
    typeACoveredCompactPlaneRotation_proj C hp e s
  have h4 : γ (4 * Real.pi) = 1 := typeACoveredCompactPlaneRotation_four_pi C hp e
  have hperiod : Function.Periodic γ (4 * Real.pi) := fun t ↦ by rw [hadd, h4, mul_one]
  have hpos : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  let I := Set.Icc (0 : ℝ) (4 * Real.pi)
  let g : I → R := γ ∘ Subtype.val
  have hg : Continuous g := γ.continuous.comp continuous_subtype_val
  have hinterval (t : ℝ) : ∃ x : I, g x = γ t := by
    let u := toIcoMod hpos 0 t
    have hu := toIcoMod_mem_Ico' hpos t
    refine ⟨⟨u, ⟨hu.1, hu.2.le⟩⟩, ?_⟩
    change γ (toIcoMod hpos 0 t) = γ t
    rw [← self_sub_toIcoDiv_zsmul hpos 0 t]
    exact hperiod.sub_zsmul_eq _
  have hRange : Set.range g = Set.range γ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
    · rintro ⟨y, rfl⟩
      exact hinterval y
  let F : Multiplicative ℝ →* R :=
    { toFun := fun t ↦ γ t.toAdd, map_one' := h₀
      map_mul' := fun s t ↦ hadd s.toAdd t.toAdd }
  have hmultiple (k : ℤ) :
      γ ((k : ℝ) * (2 * Real.pi)) = γ (2 * Real.pi) ^ k := by
    have h := map_zpow F (Multiplicative.ofAdd (2 * Real.pi)) k
    change γ (k • (2 * Real.pi)) = _ at h
    rw [zsmul_eq_mul] at h
    exact h
  have hfull : γ (2 * Real.pi) = C.z := by
    have h := (C.kernel_iff (γ (2 * Real.pi))).mp
      ((hproj _).trans (typeACompactPlaneRotation_two_pi e))
    refine h.resolve_left ?_
    intro hz
    have hzR : C.z ∉ F.range := by
      rintro ⟨s, hs⟩
      change γ s.toAdd = C.z at hs
      have h := typeACompactPlaneRotation_fin_two_kernel e
        ((hproj s.toAdd).symm.trans ((congrArg C.proj hs).trans C.proj_z))
      obtain ⟨k, hk⟩ := h
      rw [← hk, hmultiple, hz, _root_.one_zpow] at hs
      exact C.z_ne_one hs.symm
    letI : CompactSpace I := isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
    have hc : IsCompact (F.range : Set R) := by
      change IsCompact (Set.range γ)
      rw [← hRange]
      exact isCompact_range hg
    have hcomp : (F.range : Set R)ᶜ = (fun y : R ↦ C.z * y) '' (F.range : Set R) := by
      ext y
      constructor
      · intro hy
        obtain ⟨t, ht⟩ := typeACompactPlaneRotation_fin_two_surjective e (C.proj y)
        have hker : C.proj (y * (γ t)⁻¹) = 1 := by
          rw [map_mul, map_inv, hproj, ht, mul_inv_cancel]
        rcases (C.kernel_iff _).mp hker with h | h
        · exact (hy ⟨Multiplicative.ofAdd t, (mul_inv_eq_one.mp h).symm⟩).elim
        · exact ⟨γ t, ⟨Multiplicative.ofAdd t, rfl⟩, (mul_inv_eq_iff_eq_mul.mp h).symm⟩
      · rintro ⟨x, hx, rfl⟩ hy
        exact hzR (by simpa only [mul_inv_cancel_right] using F.range.mul_mem hy (F.range.inv_mem hx))
    have hclosed : IsClosed ((F.range : Set R)ᶜ) := by
      rw [hcomp]
      exact (hc.image (continuous_const.mul continuous_id)).isClosed
    have hcl : IsClopen (F.range : Set R) := ⟨hc.isClosed, by simpa using hclosed.isOpen_compl⟩
    apply hzR
    change C.z ∈ (F.range : Set R)
    rw [hcl.eq_univ ⟨1, F.range.one_mem⟩]
    exact Set.mem_univ _
  have hsurj : Function.Surjective γ := by
    intro y
    obtain ⟨t, ht⟩ := typeACompactPlaneRotation_fin_two_surjective e (C.proj y)
    have hker : C.proj (y * (γ t)⁻¹) = 1 := by
      rw [map_mul, map_inv, hproj, ht, mul_inv_cancel]
    rcases (C.kernel_iff _).mp hker with h | h
    · exact ⟨t, (mul_inv_eq_one.mp h).symm⟩
    · exact ⟨2 * Real.pi + t, by rw [hadd, hfull, ← h, inv_mul_cancel_right]⟩
  letI : CompactSpace I := isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
  have hgq : IsQuotientMap g := hg.isClosedMap.isQuotientMap hg fun y ↦ by
    obtain ⟨t, rfl⟩ := hsurj y
    exact hinterval t
  refine ⟨IsQuotientMap.of_comp continuous_subtype_val γ.continuous hgq, hfull, ?_⟩
  intro s t he
  have hk₀ : γ (s - t) = 1 := by
    have h := hadd (s - t) t
    rw [sub_add_cancel, he] at h
    exact mul_right_cancel ((one_mul (γ t)).trans h).symm
  have hk₁ : typeACompactPlaneRotation e (s - t) = 1 := by
    rw [← hproj, hk₀, map_one]
  obtain ⟨k, hk⟩ := typeACompactPlaneRotation_fin_two_kernel e hk₁
  have hk₂ : C.z ^ k = 1 := by rw [← hfull, ← hmultiple, hk, hk₀]
  have hsq : C.z ^ (2 : ℤ) = 1 := by simpa [pow_two] using C.z_mul_z
  have hEven : k % 2 = 0 := by
    rw [zpow_eq_zpow_emod k hsq] at hk₂
    by_contra h
    have hmod : k % 2 = 1 := by omega
    rw [hmod, zpow_one] at hk₂
    exact C.z_ne_one hk₂
  refine ⟨k / 2, ?_⟩
  have hki : k = k / 2 * 2 := by omega
  have hkr : (k : ℝ) = ((k / 2 : ℤ) : ℝ) * 2 := by exact_mod_cast hki
  linarith [calc
    s - t = (k : ℝ) * (2 * Real.pi) := hk.symm
    _ = ((k / 2 : ℤ) : ℝ) * (4 * Real.pi) := by rw [hkr]; ring]

end Langlands.RealCoveringGroups
