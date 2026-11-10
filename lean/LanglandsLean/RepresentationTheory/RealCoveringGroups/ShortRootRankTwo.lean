import LanglandsLean.RepresentationTheory.RealCoveringGroups.CayleyCartanRoot
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootSubspaceCompactAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.BoundedRootCompactAdjoint
import Mathlib.LinearAlgebra.RootSystem.Irreducible
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-! # Rank-two subsystems associated to short roots -/

noncomputable section

open LieAlgebra LieModule RootPairing

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- If the largest squared root length is twice that of a given root in an
irreducible split root system, the given root is half the difference of two
strongly orthogonal roots of maximal length.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_stronglyOrthogonal_long_pair_of_double_rootLength
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(IsKilling.rootSystem a).IsIrreducible]
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ) (i : a.root)
    (hdouble : ∃ j, B.rootLength j = 2 * B.rootLength i)
    (hmax : ∀ j, B.rootLength j ≤ 2 * B.rootLength i) :
    let P := IsKilling.rootSystem a
    ∃ u v : a.root, P.IsStronglyOrthogonal u v ∧
      B.rootLength u = 2 * B.rootLength i ∧ B.rootLength v = 2 * B.rootLength i ∧
      P.root u - P.root v = (2 : ℝ) • P.root i ∧ P.pairingIn ℤ i u = 1 := by
  let P := IsKilling.rootSystem a
  obtain ⟨j, hj⟩ := hdouble
  obtain ⟨k, hk, hnonorth⟩ := P.exists_form_eq_form_and_form_ne_zero B.toInvariantForm i j
  have he : B.rootLength k = B.rootLength j := FaithfulSMul.algebraMap_injective ℤ ℝ
    (by simpa only [B.algebraMap_rootLength, RootPositiveForm.toInvariantForm_form] using hk)
  have hklen := he.trans hj
  have hi0 := B.rootLength_pos i
  have hlt : B.rootLength i < B.rootLength k := by omega
  have hn : P.pairingIn ℤ i k ≠ 0 := by
    intro h
    apply hnonorth
    apply (B.toInvariantForm.apply_root_root_zero_iff i k).mpr
    rw [← P.algebraMap_pairingIn ℤ, h, map_zero]
  have hne : P.root i ≠ P.root k :=
    fun h ↦ (ne_of_lt hlt) (congrArg B.rootLength (P.root.injective h))
  have hneg : P.root i ≠ -P.root k := by
    intro h
    have h' : i = P.reflectionPerm k k := P.root.injective
      (by rwa [P.root_reflectionPerm, P.reflection_apply_self])
    exact (ne_of_lt hlt) (h' ▸ B.rootLength_reflectionPerm_self k)
  have hpos (u : a.root) (hu : B.rootLength u = 2 * B.rootLength i) :
      P.pairingIn ℤ u i = 2 * P.pairingIn ℤ i u := by
    have h := B.pairingIn_mul_eq_pairingIn_mul_swap i u
    rw [hu, ← mul_assoc] at h
    rw [mul_comm (P.pairingIn ℤ i u) 2] at h
    exact mul_right_cancel₀ hi0.ne' h
  have hq : P.pairingIn ℤ i k = 1 ∨ P.pairingIn ℤ i k = -1 := by
    have hpair := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' i k hne hneg
    have hswap := hpos k hklen
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpair
    rcases hpair with h | h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨h₁, h₂⟩ := h <;> omega
  have hu : ∃ u : a.root, B.rootLength u = 2 * B.rootLength i ∧ P.pairingIn ℤ i u = 1 := by
    rcases hq with h | h
    · exact ⟨k, hklen, h⟩
    · refine ⟨P.reflectionPerm k k, (B.rootLength_reflectionPerm_self k).trans hklen, ?_⟩
      rw [P.pairingIn_reflectionPerm_self_right, h, neg_neg]
  obtain ⟨u, hu, hpair⟩ := hu
  let v := P.reflectionPerm i u
  have hvlen : B.rootLength v = B.rootLength u := FaithfulSMul.algebraMap_injective ℤ ℝ (by
    rw [B.algebraMap_rootLength, B.algebraMap_rootLength]
    change B.toInvariantForm.form (P.root v) (P.root v) = B.toInvariantForm.form (P.root u) (P.root u)
    rw [show P.root v = P.reflection i (P.root u) from P.root_reflectionPerm i u,
      B.toInvariantForm.apply_reflection_reflection])
  have htwo : P.pairingIn ℤ u i = 2 := by rw [hpos u hu, hpair]; norm_num
  have hvroot : P.root v = P.root u - (2 : ℝ) • P.root i := by
    rw [show P.root v = P.reflection i (P.root u) from P.root_reflectionPerm i u,
      RootPairing.reflection_apply]
    change P.root u - P.pairing u i • P.root i = _
    rw [← P.algebraMap_pairingIn ℤ, htwo]
    norm_num
  have horth : P.root v (IsKilling.coroot u.1) = 0 := by
    rw [hvroot, LinearMap.sub_apply, LinearMap.smul_apply]
    change P.pairing u u - (2 : ℝ) • P.pairing i u = 0
    rw [P.pairing_same, ← P.algebraMap_pairingIn ℤ, hpair]
    norm_num
  have hstrong := isStronglyOrthogonal_of_rootLength_max_in_subspace a B ⊤ u v
    (fun j _ ↦ hu.symm ▸ hmax j) Submodule.mem_top Submodule.mem_top horth
  refine ⟨u, v, hstrong, hu, hvlen.trans hu, ?_, hpair⟩
  rw [hvroot]
  abel

section ShortString

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
  [(IsKilling.rootSystem a).IsNotG2]

set_option backward.isDefEq.respectTransparency false in
private theorem eq_zero_of_coroot_value_four (γ : a.root)
    (χ : a →ₗ[ℝ] ℝ) (x : L) (hx : x ∈ rootSpace a (χ : a → ℝ))
    (hχ : χ (IsKilling.coroot γ.1) = 4) : x = 0 := by
  by_contra hx₀
  have hW : rootSpace a (χ : a → ℝ) ≠ ⊥ := fun hz ↦ hx₀ (by simpa only
    [hz, LieSubmodule.mem_bot] using hx)
  let w : Weight ℝ a L := ⟨(χ : a → ℝ), hW⟩
  have hw : w.IsNonZero := by
    intro hz
    have hh := congrFun hz (IsKilling.coroot γ.1)
    change χ (IsKilling.coroot γ.1) = 0 at hh
    rw [hχ] at hh
    norm_num at hh
  let j : a.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  let P := IsKilling.rootSystem a
  have hcast : (algebraMap ℤ ℝ) (P.pairingIn ℤ j γ) = χ (IsKilling.coroot γ.1) :=
    P.algebraMap_pairingIn ℤ j γ
  have hpair := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) j γ
  rw [hχ] at hcast
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
  rcases hpair with hv | hv | hv | hv | hv <;> rw [hv] at hcast <;> norm_num at hcast

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- For the three-term string through a short root with a long upper end,
the prescribed split triples give bracket coefficients of absolute values
one and two for the two directions along the first step.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_normalized_short_string_brackets
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (γ α u : a.root) (e f x y z w : L)
    (htγ : IsSl2Triple ((IsKilling.coroot γ.1 : a) : L) e f)
    (htα : IsSl2Triple ((IsKilling.coroot α.1 : a) : L) x y)
    (htu : IsSl2Triple ((IsKilling.coroot u.1 : a) : L) z w)
    (he : e ∈ rootSpace a (γ.1 : a → ℝ))
    (hf : f ∈ rootSpace a (-(γ.1 : a → ℝ)))
    (hx : x ∈ rootSpace a (α.1 : a → ℝ))
    (hy : y ∈ rootSpace a (-(α.1 : a → ℝ)))
    (hz : z ∈ rootSpace a (u.1 : a → ℝ))
    (hw : w ∈ rootSpace a (-(u.1 : a → ℝ)))
    (hθe : θ e = -f) (hθx : θ x = -y) (hθz : θ z = -w)
    (hsum : (u.1 : a →ₗ[ℝ] ℝ) = (γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (huγ : u.1 (IsKilling.coroot γ.1) = 2)
    (huα : u.1 (IsKilling.coroot α.1) = 2)
    (hαu : α.1 (IsKilling.coroot u.1) = 1) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ⁅f, z⁆ = r • x ∧ ⁅e, x⁆ = (2 * r) • z := by
  let Hγ : a := IsKilling.coroot γ.1
  let Hα : a := IsKilling.coroot α.1
  let Hu : a := IsKilling.coroot u.1
  let B := killingForm ℝ L
  let l : a →ₗ[ℝ] ℝ := γ.1
  let m : a →ₗ[ℝ] ℝ := α.1
  let n : a →ₗ[ℝ] ℝ := u.1
  have hEzu : ⁅e, z⁆ ∈ rootSpace a ((l + n : a →ₗ[ℝ] ℝ) : a → ℝ) :=
    lie_mem_genWeightSpace_of_mem_genWeightSpace he hz
  have hEz : ⁅e, z⁆ = 0 := eq_zero_of_coroot_value_four a γ (l + n) _ hEzu (by
    rw [LinearMap.add_apply]
    change γ.1 (IsKilling.coroot γ.1) + u.1 (IsKilling.coroot γ.1) = 4
    rw [IsKilling.root_apply_coroot (a.isNonZero_coe_root γ), huγ]
    norm_num)
  have hFz : ⁅f, z⁆ ∈ rootSpace a (α.1 : a → ℝ) := by
    have h := lie_mem_genWeightSpace_of_mem_genWeightSpace hf hz
    change ⁅f, z⁆ ∈ rootSpace a ((-l + n : a →ₗ[ℝ] ℝ) : a → ℝ) at h
    have heq : -l + n = m := by change -l + (u.1 : a →ₗ[ℝ] ℝ) = m; rw [hsum]; abel
    change ⁅f, z⁆ ∈ rootSpace a (m : a → ℝ)
    simpa only [heq] using h
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero'
    (K := ℝ) (⟨x, hx⟩ : rootSpace a (α.1 : a → ℝ))
    (by simpa using htα.e_ne_zero)).mp
    (IsKilling.finrank_rootSpace_eq_one α.1 (a.isNonZero_coe_root α)) ⟨_, hFz⟩
  have hFz' : r • x = ⁅f, z⁆ := congrArg Subtype.val hr
  have hHγz : ⁅(Hγ : L), z⁆ = (2 : ℝ) • z :=
    (IsKilling.lie_eq_smul_of_mem_rootSpace hz Hγ).trans (by rw [huγ])
  have hEfx : r • ⁅e, x⁆ = (2 : ℝ) • z := by
    rw [← lie_smul, hFz', leibniz_lie, htγ.lie_e_f, hEz, lie_zero, add_zero]
    exact hHγz
  have hYf : r • ⁅y, f⁆ = (2 : ℝ) • w := by
    have h := congrArg θ hEfx
    rw [map_smul, map_smul, θ.map_lie, hθe, hθx, hθz, neg_lie, lie_neg, neg_neg,
      ← lie_skew f y, smul_neg, smul_neg, neg_inj] at h
    exact h
  have hFuα : ⁅w, (Hα : L)⁆ = (2 : ℝ) • w := by
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace hw Hα
    change ⁅(Hα : L), w⁆ = (-u.1 (IsKilling.coroot α.1)) • w at h
    rw [huα] at h
    rw [← lie_skew, h, neg_smul, neg_neg]
  have hFαu : ⁅y, (Hu : L)⁆ = y := by
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace hy Hu
    change ⁅(Hu : L), y⁆ = (-α.1 (IsKilling.coroot u.1)) • y at h
    rw [hαu] at h
    rw [← lie_skew, h, neg_one_smul, neg_neg]
  have hratio : B x y = 2 * B z w := calc
    B x y = B x ⁅y, (Hu : L)⁆ := by rw [hFαu]
    _ = B (Hα : L) (Hu : L) := by
      rw [← traceForm_apply_lie_apply ℝ L L x y (Hu : L), htα.lie_e_f]
    _ = B (Hu : L) (Hα : L) := traceForm_comm ℝ L L _ _
    _ = B z ⁅w, (Hα : L)⁆ := by
      rw [← traceForm_apply_lie_apply ℝ L L z w (Hα : L), htu.lie_e_f]
    _ = 2 * B z w := by rw [hFuα, map_smul, smul_eq_mul]
  have hBpos : 0 < B z w := by
    have h := hθ.2 z htu.e_ne_zero
    change 0 < -B z (θ z) at h
    rw [hθz, map_neg, neg_neg] at h
    exact h
  have hB' : r * B x y = B z ⁅y, f⁆ := calc
    r * B x y = B (r • x) y := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = B ⁅f, z⁆ y := by rw [hFz']
    _ = B z ⁅y, f⁆ := by
      rw [traceForm_comm ℝ L L ⁅f, z⁆ y, ← traceForm_apply_lie_apply ℝ L L y f z]
      exact traceForm_comm ℝ L L _ _
  have hB'' : r * B z ⁅y, f⁆ = 2 * B z w := by
    rw [← smul_eq_mul, ← map_smul, hYf, map_smul, smul_eq_mul]
  have hr2 : r * r = 1 := by
    apply mul_right_cancel₀ (ne_of_gt hBpos)
    rw [hratio] at hB'
    calc
      r * r * B z w = (r * (r * (2 * B z w))) / 2 := by ring
      _ = (r * B z ⁅y, f⁆) / 2 := by rw [hB']
      _ = 1 * B z w := by rw [hB'']; ring
  have hrsign : r = 1 ∨ r = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    simpa only [pow_two, mul_one] using hr2)
  refine ⟨r, hrsign, hFz'.symm, ?_⟩
  calc
    ⁅e, x⁆ = r • (r • ⁅e, x⁆) := by rw [smul_smul, hr2, one_smul]
    _ = (2 * r) • z := by rw [hEfx, smul_smul, mul_comm]

omit [FiniteDimensional ℝ L] [IsKilling ℝ L] in
private theorem short_string_compact_brackets
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : Function.Involutive θ)
    (e f x y z w v t : L) (r s : ℝ)
    (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1)
    (hθe : θ e = -f) (hθx : θ x = -y) (hθz : θ z = -w) (hθv : θ v = -t)
    (hex : ⁅e, x⁆ = (2 * r) • z) (hfx : ⁅f, x⁆ = (2 * s) • v)
    (hfz : ⁅f, z⁆ = r • x) (hev : ⁅e, v⁆ = s • x)
    (hez : ⁅e, z⁆ = 0) (hfv : ⁅f, v⁆ = 0) :
    ⁅e - f, x - y⁆ = (2 * r) • (z - w) - (2 * s) • (v - t) ∧
      ⁅e - f, ⁅e - f, x - y⁆⁆ = (-4 : ℝ) • (x - y) := by
  let Z := e - f
  have hθf : θ f = -e := by
    have h := hθ e
    rw [hθe, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hZ : θ Z = Z := by
    change θ (e - f) = e - f
    rw [map_sub, hθe, hθf]
    abel
  have hθlie (a : L) : θ ⁅Z, a⁆ = ⁅Z, θ a⁆ := by rw [θ.map_lie, hZ]
  have hsum : x - y = x + θ x := by rw [hθx, sub_eq_add_neg]
  have hZx : ⁅Z, x⁆ = (2 * r) • z - (2 * s) • v := by
    change ⁅e - f, x⁆ = _
    rw [sub_lie, hex, hfx]
  have hZz : ⁅Z, z⁆ = -(r • x) := by
    change ⁅e - f, z⁆ = _
    rw [sub_lie, hez, hfz, zero_sub]
  have hZv : ⁅Z, v⁆ = s • x := by
    change ⁅e - f, v⁆ = _
    rw [sub_lie, hfv, hev, sub_zero]
  have hrr : r * r = 1 := by rcases hr with h | h <;> rw [h] <;> norm_num
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hZZx : ⁅Z, ⁅Z, x⁆⁆ = (-4 : ℝ) • x := by
    rw [hZx, lie_sub, lie_smul, lie_smul, hZz, hZv, smul_neg, smul_smul, smul_smul,
      mul_assoc, mul_assoc, hrr, hss, mul_one]
    module
  constructor
  · change ⁅Z, x - y⁆ = _
    rw [hsum, lie_add, ← hθlie, hZx, map_sub, map_smul, map_smul, hθz, hθv]
    module
  · change ⁅Z, ⁅Z, x - y⁆⁆ = _
    rw [hsum, lie_add, lie_add, ← hθlie x, ← hθlie ⁅Z, x⁆, hZZx, map_smul, smul_add]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- In the short-root string with long ends, the compact bracket is
twice a signed sum of the two prescribed long-root generators. The
square of the compact adjoint action is multiplication by minus four
on the middle compact generator.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_brackets_normalizedShortGenerators
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (ha : ∀ h : a, θ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = θ (φ j X))
    (γ α u v : a.root)
    (hu : (u.1 : a →ₗ[ℝ] ℝ) = (γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (hv : (v.1 : a →ₗ[ℝ] ℝ) = -(γ.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ))
    (huγ : u.1 (IsKilling.coroot γ.1) = 2) (hvγ : v.1 (IsKilling.coroot γ.1) = -2)
    (huα : u.1 (IsKilling.coroot α.1) = 2) (hvα : v.1 (IsKilling.coroot α.1) = 2)
    (hαu : α.1 (IsKilling.coroot u.1) = 1) (hαv : α.1 (IsKilling.coroot v.1) = 1) :
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ r s : ℝ, (r = 1 ∨ r = -1) ∧ (s = 1 ∨ s = -1) ∧
      ⁅Z γ, Z α⁆ = (2 * r) • Z u - (2 * s) • Z v ∧
      ⁅Z γ, ⁅Z γ, Z α⁆⁆ = (-4 : ℝ) • Z α := by
  let P := IsKilling.rootSystem a
  let E (j : a.root) := φ j sl2E
  let F (j : a.root) := φ j sl2F
  have htr (j : a.root) : IsSl2Triple ((IsKilling.coroot j.1 : a) : L) (E j) (F j) := by
    rw [← cartan_root_hom_H_eq_coroot a θ ha j (φ j) (hφ j) (he j) (hτ j)]
    exact sl2Hom_imageTriple (φ j) (hφ j)
  have hE (j : a.root) : E j ∈ rootSpace a (j.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace L _ (he j)
  have hF (j : a.root) : F j ∈ rootSpace a (-(j.1 : a → ℝ)) :=
    cartan_root_hom_F_mem_rootSpace a θ ha j (φ j) (he j) (hτ j)
  have hEF (j : a.root) : θ (E j) = - F j := by
    simpa only [E, F, sl2NegativeTranspose_E, map_neg] using (hτ j sl2E).symm
  obtain ⟨r, hr, hr₁, hr₂⟩ := exists_normalized_short_string_brackets a θ hθ γ α u
    (E γ) (F γ) (E α) (F α) (E u) (F u) (htr γ) (htr α) (htr u)
    (hE γ) (hF γ) (hE α) (hF α) (hE u) (hF u) (hEF γ) (hEF α) (hEF u)
    hu huγ huα hαu
  let γ' := P.reflectionPerm γ γ
  have hγ' : (γ'.1 : a →ₗ[ℝ] ℝ) = -(γ.1 : a →ₗ[ℝ] ℝ) := by
    change P.root (P.reflectionPerm γ γ) = - P.root γ
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hcγ' : IsKilling.coroot γ'.1 = -IsKilling.coroot γ.1 := by
    change P.coroot (P.reflectionPerm γ γ) = - P.coroot γ
    rw [P.coroot_reflectionPerm, P.coreflection_apply_self]
  have htr' : IsSl2Triple ((IsKilling.coroot γ'.1 : a) : L) (F γ) (E γ) := by
    rw [hcγ']
    exact (htr γ).symm
  have hF' : F γ ∈ rootSpace a (γ'.1 : a → ℝ) := by
    change F γ ∈ rootSpace a ((γ'.1 : a →ₗ[ℝ] ℝ) : a → ℝ)
    rw [hγ']
    exact hF γ
  have hE' : E γ ∈ rootSpace a (-(γ'.1 : a → ℝ)) := by
    change E γ ∈ rootSpace a ((-(γ'.1 : a →ₗ[ℝ] ℝ)) : a → ℝ)
    rw [hγ', LinearMap.coe_neg, neg_neg]
    exact hE γ
  have hFE : θ (F γ) = - E γ := by
    have h := hθ.1 (E γ)
    rw [hEF, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hv' : (v.1 : a →ₗ[ℝ] ℝ) = (γ'.1 : a →ₗ[ℝ] ℝ) + (α.1 : a →ₗ[ℝ] ℝ) := by
    rw [hγ']
    exact hv
  have hvγ' : v.1 (IsKilling.coroot γ'.1) = 2 := by
    change (v.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot γ'.1) = 2
    rw [hcγ', map_neg]
    change - v.1 (IsKilling.coroot γ.1) = 2
    rw [hvγ, neg_neg]
  obtain ⟨s, hs, hs₁, hs₂⟩ := exists_normalized_short_string_brackets a θ hθ γ' α v
    (F γ) (E γ) (E α) (F α) (E v) (F v) htr' (htr α) (htr v)
    hF' hE' (hE α) (hF α) (hE v) (hF v) hFE (hEF α) (hEF v)
    hv' hvγ' hvα hαv
  have hEnd (j k : a.root) {x : L} (hx : x ∈ rootSpace a (j.1 : a → ℝ))
      (hjk : k.1 (IsKilling.coroot j.1) = 2) :
      ∀ y ∈ rootSpace a (k.1 : a → ℝ), ⁅x, y⁆ = 0 := by
    intro y hy
    apply eq_zero_of_coroot_value_four a j
      ((j.1 : a →ₗ[ℝ] ℝ) + (k.1 : a →ₗ[ℝ] ℝ)) _ (lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy)
    rw [LinearMap.add_apply]
    change j.1 (IsKilling.coroot j.1) + k.1 (IsKilling.coroot j.1) = 4
    rw [IsKilling.root_apply_coroot (a.isNonZero_coe_root j), hjk]
    norm_num
  have hbez := hEnd γ u (hE γ) huγ (E u) (hE u)
  have hbfv := hEnd γ' v hF' hvγ' (E v) (hE v)
  obtain ⟨hfirst, hsecond⟩ := short_string_compact_brackets θ hθ.1
    (E γ) (F γ) (E α) (F α) (E u) (F u) (E v) (F v) r s hr hs
    (hEF γ) (hEF α) (hEF u) (hEF v) hr₂ hs₂ hr₁ hs₁ hbez hbfv
  intro Z
  refine ⟨r, s, hr, hs, ?_, ?_⟩
  · simpa only [Z, normalizedRootGenerator_eq, E, F] using hfirst
  · simpa only [Z, normalizedRootGenerator_eq, E, F] using hsecond

end ShortString

section ShortCoordinates

variable (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Two orthogonal long roots whose half-sum is a short root determine
the other short direction and the Cartan integers of its three-term
root string through the given short root.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_short_string_of_half_sum_orthogonal_long_roots
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ) (α u v : a.root)
    (hu : B.rootLength u = 2 * B.rootLength α) (hv : B.rootLength v = 2 * B.rootLength α)
    (huv : (IsKilling.rootSystem a).pairing u v = 0)
    (hsum : (IsKilling.rootSystem a).root u + (IsKilling.rootSystem a).root v =
      (2 : ℝ) • (IsKilling.rootSystem a).root α) :
    let P := IsKilling.rootSystem a
    ∃ γ : a.root, B.rootLength γ = B.rootLength α ∧
      P.root u = P.root γ + P.root α ∧ P.root v = - P.root γ + P.root α ∧
      P.pairing u γ = 2 ∧ P.pairing v γ = -2 ∧
      P.pairing u α = 2 ∧ P.pairing v α = 2 ∧
      P.pairing α u = 1 ∧ P.pairing α v = 1 := by
  let P := IsKilling.rootSystem a
  let G := B.toInvariantForm
  have hvu : P.pairing v u = 0 :=
    (G.apply_root_root_zero_iff v u).mp (by
      have h : G.form (P.root v) (P.root u) = G.form (P.root u) (P.root v) :=
        G.symm.eq (P.root v) (P.root u)
      exact h.trans ((G.apply_root_root_zero_iff u v).mpr huv))
  have heval (j : a.root) : P.pairing u j + P.pairing v j = 2 * P.pairing α j := by
    have h := LinearMap.congr_fun hsum (P.coroot j)
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    exact h
  have hαu : P.pairing α u = 1 := by
    have h := heval u
    rw [P.pairing_same, hvu, add_zero] at h
    linarith
  have hαv : P.pairing α v = 1 := by
    have h := heval v
    rw [P.pairing_same, huv, zero_add] at h
    linarith
  let γ := P.reflectionPerm v α
  have hγ : P.root γ = P.root α - P.root v := by
    rw [show P.root γ = P.reflection v (P.root α) from P.root_reflectionPerm v α, RootPairing.reflection_apply]
    change P.root α - P.pairing α v • P.root v = _
    rw [hαv, one_smul]
  have hγlen : B.rootLength γ = B.rootLength α := FaithfulSMul.algebraMap_injective ℤ ℝ (by
    rw [B.algebraMap_rootLength, B.algebraMap_rootLength]
    change G.form (P.root γ) (P.root γ) = G.form (P.root α) (P.root α)
    rw [show P.root γ = P.reflection v (P.root α) from P.root_reflectionPerm v α,
      G.apply_reflection_reflection])
  have hγu : P.pairing γ u = 1 := by
    have h := LinearMap.congr_fun hγ (P.coroot u)
    change P.pairing γ u = P.pairing α u - P.pairing v u at h
    rw [h, hαu, hvu, sub_zero]
  have hγv : P.pairing γ v = -1 := by
    have h := LinearMap.congr_fun hγ (P.coroot v)
    change P.pairing γ v = P.pairing α v - P.pairing v v at h
    rw [h, hαv, P.pairing_same]
    norm_num
  have hpair (i j : a.root) (h : B.rootLength j = 2 * B.rootLength i) :
      P.pairing j i = 2 * P.pairing i j := by
    have hs := B.pairingIn_mul_eq_pairingIn_mul_swap i j
    rw [h, ← mul_assoc, mul_comm (P.pairingIn ℤ i j) 2] at hs
    have hp := mul_right_cancel₀ (B.rootLength_pos i).ne' hs
    change P.pairingIn ℤ j i = 2 * P.pairingIn ℤ i j at hp
    have hcast := congrArg (algebraMap ℤ ℝ) hp
    simpa only [map_mul, P.algebraMap_pairingIn, map_ofNat] using hcast
  have huEq : P.root u = P.root γ + P.root α := by
    calc
      P.root u = (2 : ℝ) • P.root α - P.root v := eq_sub_of_add_eq hsum
      _ = P.root γ + P.root α := by rw [hγ]; module
  have hvEq : P.root v = - P.root γ + P.root α := by
    rw [hγ]
    abel
  refine ⟨γ, hγlen, huEq, hvEq, ?_, ?_, ?_, ?_, hαu, hαv⟩
  · rw [hpair γ u (hγlen.symm ▸ hu), hγu]
    norm_num
  · rw [hpair γ v (hγlen.symm ▸ hv), hγv]
    norm_num
  · rw [hpair α u hu, hαu]
    norm_num
  · rw [hpair α v hv, hαv]
    norm_num

end ShortCoordinates

set_option backward.isDefEq.respectTransparency false in
/-- If reflection in the half-sum root takes one long end to the
negative of the other and the short-long Cartan integer is one,
the coroot of the half-sum root is the sum of the two end coroots.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem coroot_eq_add_of_root_half_sum
    {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (α u v : ι)
    (hsum : P.root u + P.root v = (2 : R) • P.root α)
    (huα : P.pairing u α = 2) (hαu : P.pairing α u = 1) :
    P.coroot α = P.coroot u + P.coroot v := by
  have hrefl : P.reflectionPerm α u = P.reflectionPerm v v := by
    apply P.root.injective
    rw [P.root_reflectionPerm α u, P.root_reflectionPerm v v, P.reflection_apply_self,
      RootPairing.reflection_apply]
    change P.root u - P.pairing u α • P.root α = -P.root v
    rw [huα, ← hsum]
    abel
  have h := congrArg P.coroot hrefl
  rw [P.coroot_reflectionPerm α u, P.coroot_reflectionPerm v v, P.coreflection_apply_self,
    P.coreflection_apply] at h
  change P.coroot u - P.pairing α u • P.coroot α = -P.coroot v at h
  rw [hαu, one_smul] at h
  calc
    P.coroot α = P.coroot u - (P.coroot u - P.coroot α) := by abel
    _ = P.coroot u + P.coroot v := by rw [h, sub_neg_eq_add]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A root in the plane of two orthogonal long roots with pairing two
against the short half-sum coroot is one of the two long ends or the
short half-sum, under the Cartan integer bound at the long roots.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem root_eq_of_pairing_two_in_orthogonal_root_plane
    {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [P.IsCrystallographic]
    (β u v δ : ι) (huv : P.pairing u v = 0) (hvu : P.pairing v u = 0)
    (hroot : P.root u + P.root v = (2 : R) • P.root β)
    (hcor : P.coroot β = P.coroot u + P.coroot v)
    (hplane : ∃ a b : R, P.root δ = a • P.root u + b • P.root v)
    (hδ : P.pairing δ β = 2)
    (hu : P.pairingIn ℤ δ u ≤ 2) (hv : P.pairingIn ℤ δ v ≤ 2) :
    δ = u ∨ δ = β ∨ δ = v := by
  let m := P.pairingIn ℤ δ u
  let n := P.pairingIn ℤ δ v
  have hm : (m : R) = P.pairing δ u := P.algebraMap_pairingIn ℤ δ u
  have hn : (n : R) = P.pairing δ v := P.algebraMap_pairingIn ℤ δ v
  have hsum : m + n = 2 := by
    apply Int.cast_injective (α := R)
    rw [Int.cast_add, hm, hn, Int.cast_ofNat, ← P.root_coroot_eq_pairing, ← P.root_coroot_eq_pairing,
      ← map_add, ← hcor, P.root_coroot_eq_pairing, hδ]
  have hcases : (m = 2 ∧ n = 0) ∨ (m = 1 ∧ n = 1) ∨ (m = 0 ∧ n = 2) := by
    change m ≤ 2 at hu
    change n ≤ 2 at hv
    omega
  obtain ⟨a, b, hab⟩ := hplane
  have hpair (j : ι) : P.pairing δ j = a * P.pairing u j + b * P.pairing v j := by
    rw [← P.root_coroot_eq_pairing, hab, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      P.root_coroot_eq_pairing, P.root_coroot_eq_pairing]
  have ha : a = (m : R) / 2 := by
    rw [hm, hpair u, P.pairing_same, hvu, mul_zero, add_zero]
    field_simp
  have hb : b = (n : R) / 2 := by
    rw [hn, hpair v, P.pairing_same, huv, mul_zero, zero_add]
    field_simp
  rw [ha, hb] at hab
  rcases hcases with h | h | h
  · left
    apply P.root.injective
    rw [h.1, h.2] at hab
    simpa using hab
  · right
    left
    apply P.root.injective
    rw [h.1, h.2] at hab
    rw [hab, ← smul_add, hroot, smul_smul]
    norm_num
  · right
    right
    apply P.root.injective
    rw [h.1, h.2] at hab
    simpa using hab

set_option backward.isDefEq.respectTransparency false in
/-- The signed half-sum of the two long ends is a short root whose
coroot is the corresponding signed sum of the long coroots.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_root_coroot_eq_signed_long_sum
    {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (γ α u v : ι)
    (hu : P.root u = P.root γ + P.root α)
    (hv : P.root v = -P.root γ + P.root α)
    (huγ : P.pairing u γ = 2) (huα : P.pairing u α = 2)
    (hαu : P.pairing α u = 1)
    (r s : R) (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1) :
    ∃ δ : ι, P.root δ = (r / 2) • P.root u - (s / 2) • P.root v ∧
      P.coroot δ = r • P.coroot u - s • P.coroot v := by
  have hsumα : P.root u + P.root v = (2 : R) • P.root α := by
    rw [hu, hv]
    module
  have hcorα : P.coroot α = P.coroot u + P.coroot v :=
    coroot_eq_add_of_root_half_sum P α u v hsumα huα hαu
  have hγu : P.pairing γ u = 1 := by
    have h : P.pairing u u = P.pairing γ u + P.pairing α u := by
      rw [← P.root_coroot_eq_pairing, hu, map_add, LinearMap.add_apply,
        P.root_coroot_eq_pairing, P.root_coroot_eq_pairing]
    rw [P.pairing_same, hαu] at h
    linear_combination -h
  let v' := P.reflectionPerm v v
  have hv' : P.root v' = -P.root v := by
    change P.root (P.reflectionPerm v v) = -P.root v
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hcv' : P.coroot v' = -P.coroot v := by
    change P.coroot (P.reflectionPerm v v) = -P.coroot v
    rw [P.coroot_reflectionPerm, P.coreflection_apply_self]
  have hsumγ : P.root u + P.root v' = (2 : R) • P.root γ := by
    rw [hu, hv', hv]
    module
  have hcorγ : P.coroot γ = P.coroot u - P.coroot v := by
    simpa only [hcv', sub_eq_add_neg] using
      coroot_eq_add_of_root_half_sum P γ u v' hsumγ huγ hγu
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · refine ⟨γ, ?_, ?_⟩
    · rw [hu, hv]
      module
    · rw [hcorγ]
      module
  · refine ⟨α, ?_, ?_⟩
    · rw [hu, hv]
      module
    · rw [hcorα]
      module
  · refine ⟨P.reflectionPerm α α, ?_, ?_⟩
    · rw [P.root_reflectionPerm, P.reflection_apply_self, hu, hv]
      module
    · rw [P.coroot_reflectionPerm, P.coreflection_apply_self, hcorα]
      module
  · refine ⟨P.reflectionPerm γ γ, ?_, ?_⟩
    · rw [P.root_reflectionPerm, P.reflection_apply_self, hu, hv]
      module
    · rw [P.coroot_reflectionPerm, P.coreflection_apply_self, hcorγ]
      module


end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- An imaginary half-sum root is compact if a nonzero fixed vector has coroot
weight minus two and centralizes the common kernel of the two noncompact ends.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem compact_short_root_of_eigenvector_in_orthogonal_plane
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℂ⁆ L) (hθ : Function.Involutive θ)
    (β u v : b.root)
    (huv : (IsKilling.rootSystem b).pairing u v = 0)
    (hvu : (IsKilling.rootSystem b).pairing v u = 0)
    (hroot : (IsKilling.rootSystem b).root u + (IsKilling.rootSystem b).root v =
      (2 : ℂ) • (IsKilling.rootSystem b).root β)
    (hcor : IsKilling.coroot β.1 = IsKilling.coroot u.1 + IsKilling.coroot v.1)
    (hbound : ∀ i : b.root, (IsKilling.rootSystem b).pairingIn ℤ i u ≤ 2 ∧
      (IsKilling.rootSystem b).pairingIn ℤ i v ≤ 2)
    (hImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β.1 z' = β.1 z)
    (hnu : ∀ z ∈ rootSpace b (u.1 : b → ℂ), θ z = -z)
    (hnv : ∀ z ∈ rootSpace b (v.1 : b → ℂ), θ z = -z)
    (x : L) (hx : x ≠ 0) (hθx : θ x = x)
    (hX : ⁅((IsKilling.coroot β.1 : b) : L), x⁆ = (-2 : ℂ) • x)
    (hker : ∀ z : b, u.1 z = 0 → v.1 z = 0 → ⁅(z : L), x⁆ = 0) :
    ∀ y ∈ rootSpace b (β.1 : b → ℂ), θ y = y := by
  let P := IsKilling.rootSystem b
  let p : b →ₗ[ℂ] ℂ := u.1
  let q : b →ₗ[ℂ] ℂ := v.1
  let Hu : b := IsKilling.coroot u.1
  let Hv : b := IsKilling.coroot v.1
  let U := p.ker ⊓ q.ker
  have hU (z : b) (hz : z ∈ U) : ⁅(z : L), x⁆ = 0 :=
    hker z (LinearMap.mem_ker.mp hz.1) (LinearMap.mem_ker.mp hz.2)
  obtain ⟨δ, hδ, hδU, y, hy, hny⟩ :=
    exists_root_detected_by_compact_eigenvector b θ x hx hθx (IsKilling.coroot β.1)
      (-2) (by norm_num) hX U hU
  have hδP : P.pairing δ β = 2 := by
    change δ.1 (IsKilling.coroot β.1) = 2
    simpa only [neg_neg] using hδ
  have hpHu : p Hu = 2 := P.pairing_same u
  have hpHv : p Hv = 0 := huv
  have hqHv : q Hv = 2 := P.pairing_same v
  have hqHu : q Hu = 0 := hvu
  have hplane : ∃ s t : ℂ, P.root δ = s • P.root u + t • P.root v := by
    refine ⟨δ.1 Hu / 2, δ.1 Hv / 2, ?_⟩
    ext z
    let w : b := z - (p z / 2) • Hu - (q z / 2) • Hv
    have hpw : p w = 0 := by
      dsimp only [w]
      rw [map_sub, map_sub, map_smul, map_smul, hpHu, hpHv, smul_eq_mul, smul_eq_mul]
      ring
    have hqw : q w = 0 := by
      dsimp only [w]
      rw [map_sub, map_sub, map_smul, map_smul, hqHu, hqHv, smul_eq_mul, smul_eq_mul]
      ring
    have hzero := hδU w ⟨LinearMap.mem_ker.mpr hpw, LinearMap.mem_ker.mpr hqw⟩
    change (δ.1 : b →ₗ[ℂ] ℂ) (z - (p z / 2) • Hu - (q z / 2) • Hv) = 0 at hzero
    rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hzero
    change (δ.1 : b →ₗ[ℂ] ℂ) z =
      ((δ.1 : b →ₗ[ℂ] ℂ) Hu / 2) * p z + ((δ.1 : b →ₗ[ℂ] ℂ) Hv / 2) * q z
    linear_combination hzero
  rcases root_eq_of_pairing_two_in_orthogonal_root_plane P β u v δ
      huv hvu hroot hcor hplane hδP (hbound δ).1 (hbound δ).2 with hd | hd | hd
  · subst δ
    exact (hny (hnu y hy)).elim
  · subst δ
    exact imaginary_root_is_compact_of_ne_neg b β θ hθ hImag y hy hny
  · subst δ
    exact (hny (hnv y hy)).elim



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- A root in an orthogonal two-root plane, with half the squared length of
each end, is half a signed sum of the ends.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_signs_of_half_length_in_orthogonal_root_plane
    {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι]
    (P : RootPairing ι R M N) [P.IsCrystallographic]
    (B : P.RootPositiveForm ℤ) (δ u v : ι)
    (huv : P.pairing u v = 0) (hvu : P.pairing v u = 0)
    (hu : B.rootLength u = 2 * B.rootLength δ)
    (hv : B.rootLength v = 2 * B.rootLength δ)
    (hplane : ∃ a b : R, P.root δ = a • P.root u + b • P.root v) :
    ∃ r s : R, (r = 1 ∨ r = -1) ∧ (s = 1 ∨ s = -1) ∧
      P.root δ = (r / 2) • P.root u + (s / 2) • P.root v := by
  let m := P.pairingIn ℤ δ u
  let n := P.pairingIn ℤ δ v
  have hpos := B.rootLength_pos δ
  have hsmall (j : ι) (hj : B.rootLength j = 2 * B.rootLength δ) :
      P.pairingIn ℤ δ j ∈ ({-1, 0, 1} : Set ℤ) := by
    have hnlen : B.rootLength δ ≠ B.rootLength j := by omega
    have hne : P.root δ ≠ P.root j := fun h ↦ hnlen (congrArg B.rootLength (P.root.injective h))
    have hneg : P.root δ ≠ -P.root j := by
      intro h
      apply hnlen
      rw [(P.root_eq_neg_iff).mp h, B.rootLength_reflectionPerm_self]
    by_contra hn
    have hlt := B.rootLength_lt_of_pairingIn_notMem hne hneg hn
    omega
  have hswap (j : ι) (hj : B.rootLength j = 2 * B.rootLength δ) :
      P.pairingIn ℤ j δ = 2 * P.pairingIn ℤ δ j := by
    have h := B.pairingIn_mul_eq_pairingIn_mul_swap δ j
    rw [hj, ← mul_assoc, mul_comm (P.pairingIn ℤ δ j) 2] at h
    exact mul_right_cancel₀ hpos.ne' h
  have hcast (i j : ι) : (P.pairingIn ℤ i j : R) = P.pairing i j :=
    P.algebraMap_pairingIn ℤ i j
  have hm : (m : R) = P.pairing δ u := hcast δ u
  have hn : (n : R) = P.pairing δ v := hcast δ v
  obtain ⟨a, b, hab⟩ := hplane
  have hpair (j : ι) : P.pairing δ j = a * P.pairing u j + b * P.pairing v j := by
    rw [← P.root_coroot_eq_pairing, hab, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      P.root_coroot_eq_pairing, P.root_coroot_eq_pairing]
  have ha : a = (m : R) / 2 := by
    rw [hm, hpair u, P.pairing_same, hvu, mul_zero, add_zero]
    field_simp
  have hb : b = (n : R) / 2 := by
    rw [hn, hpair v, P.pairing_same, huv, mul_zero, zero_add]
    field_simp
  have hcoord : P.root δ = ((m : R) / 2) • P.root u + ((n : R) / 2) • P.root v := by
    rwa [ha, hb] at hab
  have htwoR : (2 : R) = (m : R) ^ 2 + (n : R) ^ 2 := by
    have h := hpair δ
    rw [P.pairing_same, ← hcast u δ, ← hcast v δ, hswap u hu, hswap v hv, ha, hb] at h
    push_cast at h
    change (2 : R) = (m : R) / 2 * (2 * (m : R)) +
      (n : R) / 2 * (2 * (n : R)) at h
    linear_combination h
  have htwo : (2 : ℤ) = m ^ 2 + n ^ 2 := by exact_mod_cast htwoR
  have hmSmall := hsmall u hu
  have hnSmall := hsmall v hv
  change m ∈ ({-1, 0, 1} : Set ℤ) at hmSmall
  change n ∈ ({-1, 0, 1} : Set ℤ) at hnSmall
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmSmall hnSmall
  rcases hmSmall with hM | hM | hM <;> rcases hnSmall with hN | hN | hN
  all_goals norm_num [hM, hN] at htwo
  all_goals exact ⟨(m : R), (n : R), by norm_num [hM], by norm_num [hN], hcoord⟩


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- In an orthogonal long-root plane containing a compact imaginary short
half-sum and a noncompact long end, all compact roots of the short length
have the same coroot up to sign.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem compact_short_coroot_eq_or_eq_neg_in_orthogonal_root_plane
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℂ⁆ L) (hθ : Function.Involutive θ)
    (hθb : ∀ z : b, θ (z : L) ∈ b)
    (B : (IsKilling.rootSystem b).RootPositiveForm ℤ)
    (β u v δ : b.root)
    (huv : (IsKilling.rootSystem b).pairing u v = 0)
    (hvu : (IsKilling.rootSystem b).pairing v u = 0)
    (hsum : (IsKilling.rootSystem b).root u + (IsKilling.rootSystem b).root v =
      (2 : ℂ) • (IsKilling.rootSystem b).root β)
    (hu : B.rootLength u = 2 * B.rootLength β)
    (hv : B.rootLength v = 2 * B.rootLength β)
    (hδlen : B.rootLength δ = B.rootLength β)
    (hplane : ∃ a c : ℂ, (IsKilling.rootSystem b).root δ =
      a • (IsKilling.rootSystem b).root u + c • (IsKilling.rootSystem b).root v)
    (hImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β.1 z' = β.1 z)
    (hC : ∀ y ∈ rootSpace b (β.1 : b → ℂ), θ y = y)
    (hNC : ∀ y ∈ rootSpace b (u.1 : b → ℂ), θ y = -y)
    (hδC : ∀ y ∈ rootSpace b (δ.1 : b → ℂ), θ y = y) :
    IsKilling.coroot δ.1 = IsKilling.coroot β.1 ∨
      IsKilling.coroot δ.1 = -IsKilling.coroot β.1 := by
  let P := IsKilling.rootSystem b
  have hhalf : P.root β = (1 / 2 : ℂ) • P.root u + (1 / 2 : ℂ) • P.root v := by
    calc
      P.root β = (1 / 2 : ℂ) • ((2 : ℂ) • P.root β) := by module
      _ = (1 / 2 : ℂ) • (P.root u + P.root v) := by rw [hsum]
      _ = _ := by module
  have hβu : P.pairing β u = 1 := by
    change P.root β (P.coroot u) = 1
    rw [hhalf, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    change (1 / 2 : ℂ) • P.pairing u u + (1 / 2 : ℂ) • P.pairing v u = 1
    rw [P.pairing_same, hvu]
    norm_num
  have hβv : P.pairing β v = 1 := by
    change P.root β (P.coroot v) = 1
    rw [hhalf, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    change (1 / 2 : ℂ) • P.pairing u v + (1 / 2 : ℂ) • P.pairing v v = 1
    rw [P.pairing_same, huv]
    norm_num
  have hβuInt : P.pairingIn ℤ β u = 1 := by
    apply Int.cast_injective (α := ℂ)
    have h := (P.algebraMap_pairingIn ℤ β u).trans hβu
    change (P.pairingIn ℤ β u : ℂ) = 1 at h
    simpa only [Int.cast_one] using h
  have huβInt : P.pairingIn ℤ u β = 2 := by
    have h := B.pairingIn_mul_eq_pairingIn_mul_swap β u
    rw [hβuInt, hu, one_mul] at h
    exact mul_right_cancel₀ (B.rootLength_pos β).ne' h
  have huβ : u.1 (IsKilling.coroot β.1) = 2 :=
    (P.algebraMap_pairingIn ℤ u β).symm.trans (by rw [huβInt]; norm_num)
  let γ := P.reflectionPerm v β
  have hγroot : P.root γ = P.root β - P.root v := by
    change P.root (P.reflectionPerm v β) = _
    rw [P.root_reflectionPerm, RootPairing.reflection_apply]
    change P.root β - P.pairing β v • P.root v = _
    rw [hβv, one_smul]
  have huEq : P.root u = P.root β + P.root γ := by
    calc
      P.root u = (P.root u + P.root v) - P.root v := by abel
      _ = (2 : ℂ) • P.root β - P.root v := by rw [hsum]
      _ = _ := by rw [hγroot]; module
  obtain ⟨hγImag, hγNC⟩ := noncompact_imaginary_root_of_compact_short_and_noncompact_long
    b θ hθ hθb β γ u huEq huβ hImag hC hNC
  have hγNCn := opposite_root_is_noncompact_of_imaginary_noncompact b γ θ hθ hγImag hγNC
  have hγOppRoot : P.root (P.reflectionPerm γ γ) = -P.root γ := by
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hγOppNC : ∀ y ∈ rootSpace b ((P.reflectionPerm γ γ).1 : b → ℂ), θ y = -y := by
    intro y hy
    apply hγNCn y
    change y ∈ rootSpace b ((P.root (P.reflectionPerm γ γ)) : b → ℂ) at hy
    rw [hγOppRoot, LinearMap.coe_neg] at hy
    exact hy
  have hnot (j : b.root) (hj : ∀ y ∈ rootSpace b (j.1 : b → ℂ), θ y = -y)
      (heq : δ = j) : False := by
    subst δ
    obtain ⟨y, hy, hy₀⟩ := j.1.exists_ne_zero
    have h : y = -y := (hδC y hy).symm.trans (hj y hy)
    apply hy₀
    have hyadd : y + y = 0 := by
      calc
        y + y = y + -y := congrArg (fun z : L ↦ y + z) h
        _ = 0 := add_neg_cancel y
    have hysmul : (2 : ℂ) • y = 0 := by simpa only [two_smul] using hyadd
    exact (smul_eq_zero.mp hysmul).resolve_left (by norm_num)
  obtain ⟨r, s, hr, hs, hδroot⟩ := exists_signs_of_half_length_in_orthogonal_root_plane
    P B δ u v huv hvu (by rw [hδlen]; exact hu) (by rw [hδlen]; exact hv) hplane
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · have hd : δ = β := P.root.injective (by rw [hδroot, hhalf])
    exact Or.inl (congrArg (fun j : b.root ↦ IsKilling.coroot j.1) hd)
  · exact (hnot γ hγNC (P.root.injective (by rw [hδroot, hγroot, hhalf]; module))).elim
  · exact (hnot (P.reflectionPerm γ γ) hγOppNC (P.root.injective (by
      rw [hδroot, hγOppRoot, hγroot, hhalf]; module))).elim
  · right
    have hd : δ = P.reflectionPerm β β := P.root.injective (by
      rw [hδroot, P.root_reflectionPerm, P.reflection_apply_self, hhalf]; module)
    change P.coroot δ = -P.coroot β
    rw [hd, P.coroot_reflectionPerm, P.coreflection_apply_self]


set_option backward.isDefEq.respectTransparency false in
/-- A coroot-plane relation implies the corresponding root-plane relation
under the canonical polarization.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem root_plane_of_coroot_plane
    {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι]
    (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsRootSystem]
    (δ u v : ι)
    (hplane : ∃ a b : R, P.coroot δ = a • P.coroot u + b • P.coroot v) :
    ∃ a b : R, P.root δ = a • P.root u + b • P.root v := by
  obtain ⟨a, b, hab⟩ := hplane
  let t : R := 2 / P.RootForm (P.root δ) (P.root δ)
  have ht : t ≠ 0 := div_ne_zero (by norm_num)
    (RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) δ)
  have h := congrArg P.PolarizationEquiv.symm hab
  rw [map_add, map_smul, map_smul,
    P.polarizationEquiv_symm_apply_coroot,
    P.polarizationEquiv_symm_apply_coroot,
    P.polarizationEquiv_symm_apply_coroot] at h
  change t • P.root δ = a • ((2 / P.RootForm (P.root u) (P.root u)) • P.root u) +
    b • ((2 / P.RootForm (P.root v) (P.root v)) • P.root v) at h
  refine ⟨t⁻¹ * (a * (2 / P.RootForm (P.root u) (P.root u))),
    t⁻¹ * (b * (2 / P.RootForm (P.root v) (P.root v))), ?_⟩
  have h' := congrArg (fun z : M ↦ t⁻¹ • z) h
  simpa only [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul] using h'

set_option backward.isDefEq.respectTransparency false in
/-- A root belongs to a two-root span if and only if its coroot belongs
to the corresponding coroot span.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem root_plane_iff_coroot_plane
    {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι]
    (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsRootSystem]
    (δ u v : ι) :
    (∃ a b : R, P.root δ = a • P.root u + b • P.root v) ↔
      ∃ a b : R, P.coroot δ = a • P.coroot u + b • P.coroot v := by
  exact ⟨root_plane_of_coroot_plane P.flip δ u v, root_plane_of_coroot_plane P δ u v⟩


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Two compact imaginary roots of the short length whose coroots lie in
the plane of two orthogonal noncompact long coroots have equal or opposite coroots.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem compact_short_coroot_eq_or_eq_neg_of_common_long_coroot_plane
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
    (θ : L ≃ₗ⁅ℂ⁆ L) (hθ : Function.Involutive θ)
    (hθb : ∀ z : b, θ (z : L) ∈ b)
    (B : (IsKilling.rootSystem b).RootPositiveForm ℤ)
    (β u v δ : b.root)
    (huv : (IsKilling.rootSystem b).pairing u v = 0)
    (hvu : (IsKilling.rootSystem b).pairing v u = 0)
    (hu : B.rootLength u = 2 * B.rootLength β)
    (hv : B.rootLength v = 2 * B.rootLength β)
    (hδlen : B.rootLength δ = B.rootLength β)
    (hβplane : ∃ a c : ℂ, IsKilling.coroot β.1 =
      a • IsKilling.coroot u.1 + c • IsKilling.coroot v.1)
    (hδplane : ∃ a c : ℂ, IsKilling.coroot δ.1 =
      a • IsKilling.coroot u.1 + c • IsKilling.coroot v.1)
    (hImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ β.1 z' = β.1 z)
    (hC : ∀ y ∈ rootSpace b (β.1 : b → ℂ), θ y = y)
    (huImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ u.1 z' = u.1 z)
    (hvImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ v.1 z' = v.1 z)
    (huNC : ∀ y ∈ rootSpace b (u.1 : b → ℂ), θ y = -y)
    (hvNC : ∀ y ∈ rootSpace b (v.1 : b → ℂ), θ y = -y)
    (hδC : ∀ y ∈ rootSpace b (δ.1 : b → ℂ), θ y = y) :
    IsKilling.coroot δ.1 = IsKilling.coroot β.1 ∨
      IsKilling.coroot δ.1 = -IsKilling.coroot β.1 := by
  let P := IsKilling.rootSystem b
  obtain ⟨r, s, hr, hs, hβroot⟩ := exists_signs_of_half_length_in_orthogonal_root_plane
    P B β u v huv hvu hu hv (root_plane_of_coroot_plane P β u v hβplane)
  have hsigned (j : b.root)
      (hJImag : ∀ z : b, ∃ z' : b, θ (z : L) = (z' : L) ∧ j.1 z' = j.1 z)
      (hJNC : ∀ y ∈ rootSpace b (j.1 : b → ℂ), θ y = -y)
      (t : ℂ) (ht : t = 1 ∨ t = -1) :
      ∃ k : b.root, P.root k = t • P.root j ∧ P.coroot k = t • P.coroot j ∧
        B.rootLength k = B.rootLength j ∧
        ∀ y ∈ rootSpace b (k.1 : b → ℂ), θ y = -y := by
    rcases ht with rfl | rfl
    · exact ⟨j, (one_smul _ _).symm, (one_smul _ _).symm, rfl, hJNC⟩
    · refine ⟨P.reflectionPerm j j, ?_, ?_, B.rootLength_reflectionPerm_self j, ?_⟩
      · rw [P.root_reflectionPerm, P.reflection_apply_self, neg_one_smul]
      · rw [P.coroot_reflectionPerm, P.coreflection_apply_self, neg_one_smul]
      · intro y hy
        apply opposite_root_is_noncompact_of_imaginary_noncompact b j θ hθ hJImag hJNC y
        change y ∈ rootSpace b ((P.root (P.reflectionPerm j j)) : b → ℂ) at hy
        rw [P.root_reflectionPerm, P.reflection_apply_self, LinearMap.coe_neg] at hy
        exact hy
  obtain ⟨U, hUr, hUc, hUlen, hUNC⟩ := hsigned u huImag huNC r hr
  obtain ⟨V, hVr, hVc, hVlen, hVNC⟩ := hsigned v hvImag hvNC s hs
  have hUV : P.pairing U V = 0 := by
    change P.root U (P.coroot V) = 0
    rw [hUr, hVc, LinearMap.smul_apply, map_smul]
    change r • (s • P.pairing u v) = 0
    rw [huv, smul_zero, smul_zero]
  have hVU : P.pairing V U = 0 := by
    change P.root V (P.coroot U) = 0
    rw [hVr, hUc, LinearMap.smul_apply, map_smul]
    change s • (r • P.pairing v u) = 0
    rw [hvu, smul_zero, smul_zero]
  have hsum : P.root U + P.root V = (2 : ℂ) • P.root β := by
    rw [hUr, hVr, hβroot]
    module
  obtain ⟨a, c, hac⟩ := root_plane_of_coroot_plane P δ u v hδplane
  have hr₀ : r ≠ 0 := by rcases hr with h | h <;> rw [h] <;> norm_num
  have hs₀ : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hδroot : ∃ a c : ℂ, P.root δ = a • P.root U + c • P.root V := by
    refine ⟨a / r, c / s, ?_⟩
    rw [hUr, hVr, smul_smul, smul_smul, div_mul_cancel₀ a hr₀, div_mul_cancel₀ c hs₀]
    exact hac
  exact compact_short_coroot_eq_or_eq_neg_in_orthogonal_root_plane b θ hθ hθb B β U V δ
    hUV hVU hsum (hUlen.trans hu) (hVlen.trans hv) hδlen hδroot hImag hC hUNC hδC


set_option backward.isDefEq.respectTransparency false in
/-- A signed half-sum root of an orthogonal pair gives the positive half-sum
root of the same length by reflections in the ends.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_root_half_sum_of_signed_half_sum
    {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsCrystallographic]
    (B : P.RootPositiveForm ℤ) (δ u v : ι)
    (huv : P.pairing u v = 0) (hvu : P.pairing v u = 0)
    (r s : R) (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1)
    (hδroot : P.root δ = (r / 2) • P.root u + (s / 2) • P.root v) :
    ∃ α : ι, P.root u + P.root v = (2 : R) • P.root α ∧
      B.rootLength α = B.rootLength δ := by
  have hlen (i j : ι) : B.rootLength (P.reflectionPerm i j) = B.rootLength j := by
    apply FaithfulSMul.algebraMap_injective ℤ R
    rw [B.algebraMap_rootLength, B.algebraMap_rootLength]
    rw [P.root_reflectionPerm]
    change B.toInvariantForm.form (P.reflection i (P.root j)) (P.reflection i (P.root j)) =
      B.toInvariantForm.form (P.root j) (P.root j)
    exact B.toInvariantForm.apply_reflection_reflection i _ _
  have hδu : P.pairing δ u = r := by
    rw [← P.root_coroot_eq_pairing, hδroot, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    change (r / 2) • P.pairing u u + (s / 2) • P.pairing v u = r
    rw [P.pairing_same, hvu]
    simp only [smul_eq_mul]
    ring
  have hδv : P.pairing δ v = s := by
    rw [← P.root_coroot_eq_pairing, hδroot, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    change (r / 2) • P.pairing u v + (s / 2) • P.pairing v v = s
    rw [P.pairing_same, huv]
    simp only [smul_eq_mul]
    ring
  have hrefl (i : ι) : P.root (P.reflectionPerm i δ) =
      P.root δ - P.pairing δ i • P.root i := by
    rw [P.root_reflectionPerm, RootPairing.reflection_apply]
    rfl
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · refine ⟨δ, ?_, rfl⟩
    rw [hδroot]
    module
  · refine ⟨P.reflectionPerm v δ, ?_, hlen v δ⟩
    rw [hrefl, hδv, hδroot]
    module
  · refine ⟨P.reflectionPerm u δ, ?_, hlen u δ⟩
    rw [hrefl, hδu, hδroot]
    module
  · refine ⟨P.reflectionPerm δ δ, ?_, B.rootLength_reflectionPerm_self δ⟩
    rw [P.root_reflectionPerm, P.reflection_apply_self, hδroot]
    module

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- In an irreducible crystallographic reduced root system other than G2,
any two unequal squared root lengths have ratio two.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem rootLength_eq_two_mul_of_lt_of_isNotG2
    {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Fintype ι]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsNotG2]
    (B : P.RootPositiveForm ℤ) (i j : ι) (hij : B.rootLength i < B.rootLength j) :
    B.rootLength j = 2 * B.rootLength i := by
  obtain ⟨k, hk, hnonorth⟩ := P.exists_form_eq_form_and_form_ne_zero B.toInvariantForm i j
  have he : B.rootLength k = B.rootLength j := FaithfulSMul.algebraMap_injective ℤ R
    (by simpa only [B.algebraMap_rootLength, RootPositiveForm.toInvariantForm_form] using hk)
  have hlt : B.rootLength i < B.rootLength k := he.symm ▸ hij
  have hn : P.pairingIn ℤ i k ≠ 0 := by
    intro h
    apply hnonorth
    apply (B.toInvariantForm.apply_root_root_zero_iff i k).mpr
    rw [← P.algebraMap_pairingIn ℤ, h, map_zero]
  have hne : P.root i ≠ P.root k :=
    fun h ↦ (ne_of_lt hlt) (congrArg B.rootLength (P.root.injective h))
  have hneg : P.root i ≠ -P.root k := by
    intro h
    have h' : i = P.reflectionPerm k k := P.root.injective
      (by rwa [P.root_reflectionPerm, P.reflection_apply_self])
    exact (ne_of_lt hlt) (h' ▸ B.rootLength_reflectionPerm_self k)
  have hsmall : P.pairingIn ℤ i k ∈ ({-1, 0, 1} : Set ℤ) := by
    by_contra h
    have hwrong := B.rootLength_lt_of_pairingIn_notMem hne hneg h
    omega
  have hik : P.pairingIn ℤ i k = -1 ∨ P.pairingIn ℤ i k = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsmall
    tauto
  have hki := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) k i
  have hswap := B.pairingIn_mul_eq_pairingIn_mul_swap i k
  have hpos := B.rootLength_pos i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hki
  rw [← he]
  rcases hik with hik | hik <;> rcases hki with hki | hki | hki | hki | hki <;>
    rw [hik, hki] at hswap <;> omega

end Langlands.RealCoveringGroups
