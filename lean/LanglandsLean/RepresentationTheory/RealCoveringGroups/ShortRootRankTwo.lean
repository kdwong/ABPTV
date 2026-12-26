import LanglandsLean.RepresentationTheory.RealCoveringGroups.ShortRootStrings

/-! # Compact short roots in the complexified rank-two subsystem -/

noncomputable section

open LieAlgebra LieModule RootPairing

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
