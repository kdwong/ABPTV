import LanglandsLean.RepresentationTheory.RealCoveringGroups.StronglyOrthogonalRotations

/-! # The compact adjoint of a root of maximal length in a subspace -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

local notation "P" => IsKilling.rootSystem a

private theorem root_value_mem_of_maximal_in_addSubgroup
    (B : (P).RootPositiveForm ℤ) (U : AddSubgroup (Module.Dual ℝ a)) (α β : a.root)
    (hmax : ∀ j, (P).root j ∈ U → B.rootLength j ≤ B.rootLength α) (hβ : (P).root β ∈ U)
    (hp : (P).root β ≠ (P).root α) (hn : (P).root β ≠ -(P).root α) :
    let r := (P).root β (IsKilling.coroot α.1)
    r = -1 ∨ r = 0 ∨ r = 1 := by
  have hm : (P).pairingIn ℤ β α ∈ ({-1, 0, 1} : Set ℤ) := by
    by_contra hn'
    exact (not_lt_of_ge (hmax β hβ)) (B.rootLength_lt_of_pairingIn_notMem hp hn hn')
  have hv := (P).algebraMap_pairingIn ℤ β α
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm | hm <;> rw [hm] at hv <;> norm_num at hv ⊢ <;> aesop

/-- Within an additive subgroup of the dual Cartan, a root of maximal
length is strongly orthogonal to every root orthogonal to it.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem isStronglyOrthogonal_of_rootLength_max_in_addSubgroup
    (B : (P).RootPositiveForm ℤ) (U : AddSubgroup (Module.Dual ℝ a)) (α β : a.root)
    (hmax : ∀ j, (P).root j ∈ U → B.rootLength j ≤ B.rootLength α)
    (hα : (P).root α ∈ U) (hβ : (P).root β ∈ U)
    (horth : (P).root β (IsKilling.coroot α.1) = 0) :
    (P).IsStronglyOrthogonal α β := by
  let h := IsKilling.coroot α.1
  let l := (P).root α
  let m := (P).root β
  have hl : l h = 2 := (P).pairing_same α
  change m h = 0 at horth
  have hαβ : α ≠ β := by
    intro he
    have hv : m h = l h := congrArg (fun j ↦ (P).root j h) he.symm
    rw [horth, hl] at hv
    norm_num at hv
  have hne : l ≠ -m := by
    intro he
    have hv := DFunLike.congr_fun he h
    rw [hl, LinearMap.neg_apply, horth] at hv
    norm_num at hv
  have habsent (χ : Module.Dual ℝ a) (hχ : χ ∈ U) (hv : χ h = 2) (hχl : χ ≠ l) :
      χ ∉ Set.range (P).root := by
    rintro ⟨j, hj⟩
    have hp : (P).root j ≠ l := hj.symm ▸ hχl
    have hn : (P).root j ≠ -l := by
      intro he
      have hh' := DFunLike.congr_fun (hj.symm.trans he) h
      rw [hv, LinearMap.neg_apply, hl] at hh'
      norm_num at hh'
    have hjU : (P).root j ∈ U := hj.symm ▸ hχ
    have hs := root_value_mem_of_maximal_in_addSubgroup a B U α j hmax hjU hp hn
    change (P).root j h = -1 ∨ (P).root j h = 0 ∨ (P).root j h = 1 at hs
    rw [hj, hv] at hs
    norm_num at hs
  refine ⟨hαβ, hne, habsent (l + m) (U.add_mem hα hβ) ?_ ?_,
    habsent (l - m) (U.sub_mem hα hβ) ?_ ?_⟩
  · rw [LinearMap.add_apply, hl, horth, add_zero]
  · exact fun he ↦ (P).ne_zero β (add_left_cancel (he.trans (add_zero l).symm))
  · rw [LinearMap.sub_apply, hl, horth, sub_zero]
  · intro he
    exact (P).ne_zero β (by simpa only [sub_eq_self] using he)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- For roots in the same additive subgroup of the dual Cartan, the square
of the compact adjoint of a maximal-length root acts by minus one on the
nonparallel, nonorthogonal compact root generators.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem compact_root_adjoint_sq_of_maximal_in_addSubgroup
    (B : (P).RootPositiveForm ℤ) (U : AddSubgroup (Module.Dual ℝ a)) (α β : a.root)
    (hmax : ∀ j, (P).root j ∈ U → B.rootLength j ≤ B.rootLength α)
    (hα : (P).root α ∈ U) (hβ : (P).root β ∈ U)
    (hp : (P).root β ≠ (P).root α) (hn : (P).root β ≠ -(P).root α)
    (horth : (P).root β (IsKilling.coroot α.1) ≠ 0)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X)) :
    let Z := normalizedRootGenerator (φ α)
    let X := normalizedRootGenerator (φ β)
    ⁅Z, ⁅Z, X⁆⁆ = -X := by
  let l := (P).root α
  let μ := (P).root β
  let h := IsKilling.coroot α.1
  have hl : l h = 2 := (P).pairing_same α
  have hvanish {χ : a →ₗ[ℝ] ℝ} {x : L} (hχU : χ ∈ U)
      (hx : x ∈ rootSpace a (χ : a → ℝ)) (hval : χ h = -3 ∨ χ h = 3) : x = 0 := by
    by_contra hx₀
    have hW : rootSpace a (χ : a → ℝ) ≠ ⊥ := by
      intro heq
      apply hx₀
      simpa [heq] using hx
    let w : Weight ℝ a L := ⟨(χ : a → ℝ), hW⟩
    have hw : w.IsNonZero := by
      intro heq
      have hz : χ h = 0 := congrFun heq h
      rw [hz] at hval
      norm_num at hval
    let j : a.root := ⟨w, by
      simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using hw⟩
    have hj : (P).root j = χ := by ext s; rfl
    have hp' : (P).root j ≠ l := by
      intro heq
      have hv := DFunLike.congr_fun (hj.symm.trans heq) h
      rw [hl] at hv
      rw [hv] at hval
      norm_num at hval
    have hn' : (P).root j ≠ -l := by
      intro heq
      have hv := DFunLike.congr_fun (hj.symm.trans heq) h
      rw [LinearMap.neg_apply, hl] at hv
      rw [hv] at hval
      norm_num at hval
    have hs := root_value_mem_of_maximal_in_addSubgroup a B U α j hmax (hj.symm ▸ hχU) hp' hn'
    change (P).root j h = -1 ∨ (P).root j h = 0 ∨ (P).root j h = 1 at hs
    rw [hj] at hs
    rcases hval with hv | hv <;> rw [hv] at hs <;> norm_num at hs
  let e := φ α sl2E
  let f := φ α sl2F
  let Z := normalizedRootGenerator (φ α)
  let T := LieAlgebra.ad ℝ L Z
  let v := φ β sl2E
  have he₀ : e ∈ rootSpace a (l : a → ℝ) := weightSpace_le_genWeightSpace L _ (he α)
  have hf₀ : f ∈ rootSpace a ((-l : a →ₗ[ℝ] ℝ) : a → ℝ) :=
    cartan_root_hom_F_mem_rootSpace a ϑ ha α (φ α) (he α) (hτ α)
  have hv : v ∈ rootSpace a (μ : a → ℝ) := weightSpace_le_genWeightSpace L _ (he β)
  have hef : ⁅e, f⁆ = (h : L) := by
    change ⁅φ α sl2E, φ α sl2F⁆ = _
    rw [← (φ α).map_lie, sl2_isSl2Triple.lie_e_f,
      cartan_root_hom_H_eq_coroot a ϑ ha α (φ α) (hφ α) (he α) (hτ α)]
  have hT (x : L) : T x = ⁅e, x⁆ - ⁅f, x⁆ := by
    change ⁅normalizedRootGenerator (φ α), x⁆ = _
    rw [normalizedRootGenerator_eq, sub_lie]
  have hweight : ⁅(h : L), v⁆ = μ h • v :=
    (Langlands.RootData.mem_lieRootSpace_iff a _ _).mp hv h
  have hT₂ : T (T v) = -v := by
    have hsmall := root_value_mem_of_maximal_in_addSubgroup a B U α β hmax hβ hp hn
    change μ h = -1 ∨ μ h = 0 ∨ μ h = 1 at hsmall
    rcases hsmall with hμ | hμ | hμ
    · have hfz : ⁅f, v⁆ = 0 := hvanish (χ := -l + μ) (U.add_mem (U.neg_mem hα) hβ)
        (lie_mem_genWeightSpace_of_mem_genWeightSpace hf₀ hv)
        (Or.inl (by norm_num [LinearMap.add_apply, LinearMap.neg_apply, hl, hμ]))
      have heEz : ⁅e, ⁅e, v⁆⁆ = 0 := hvanish (χ := l + (l + μ)) (U.add_mem hα (U.add_mem hα hβ))
        (lie_mem_genWeightSpace_of_mem_genWeightSpace he₀
          (lie_mem_genWeightSpace_of_mem_genWeightSpace he₀ hv))
        (Or.inr (by norm_num [LinearMap.add_apply, hl, hμ]))
      have hfe : ⁅f, e⁆ = -(h : L) := by rw [← lie_skew, hef]
      have hfev : ⁅f, ⁅e, v⁆⁆ = v := by
        rw [leibniz_lie, hfz, hfe, lie_zero, add_zero, neg_lie, hweight, hμ,
          neg_one_smul, neg_neg]
      have hTv : T v = ⁅e, v⁆ := by rw [hT, hfz, sub_zero]
      rw [hTv, hT, heEz, hfev, zero_sub]
    · exact (horth hμ).elim
    · have hez : ⁅e, v⁆ = 0 := hvanish (χ := l + μ) (U.add_mem hα hβ)
        (lie_mem_genWeightSpace_of_mem_genWeightSpace he₀ hv)
        (Or.inr (by norm_num [LinearMap.add_apply, hl, hμ]))
      have hfFz : ⁅f, ⁅f, v⁆⁆ = 0 :=
        hvanish (χ := -l + (-l + μ)) (U.add_mem (U.neg_mem hα) (U.add_mem (U.neg_mem hα) hβ))
          (lie_mem_genWeightSpace_of_mem_genWeightSpace hf₀
            (lie_mem_genWeightSpace_of_mem_genWeightSpace hf₀ hv))
          (Or.inl (by norm_num [LinearMap.add_apply, LinearMap.neg_apply, hl, hμ]))
      have hefv : ⁅e, ⁅f, v⁆⁆ = v := by
        rw [leibniz_lie, hez, hef, lie_zero, add_zero, hweight, hμ, one_smul]
      have hTv : T v = -⁅f, v⁆ := by rw [hT, hez, zero_sub]
      rw [hTv, map_neg, hT, hefv, hfFz, sub_zero]
  have hfix : ϑ Z = Z := by
    simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator, Z] using
      (hτ α sl2CompactGenerator).symm
  have hcomm (x : L) : T (ϑ x) = ϑ (T x) := by
    change ⁅Z, ϑ x⁆ = ϑ ⁅Z, x⁆
    rw [ϑ.map_lie, hfix]
  have hX : normalizedRootGenerator (φ β) = v + ϑ v := by
    have hneg : ϑ v = -(φ β sl2F) := by
      simpa only [v, sl2NegativeTranspose_E, map_neg] using (hτ β sl2E).symm
    rw [hneg, normalizedRootGenerator_eq, sub_eq_add_neg]
  change T (T (normalizedRootGenerator (φ β))) = -normalizedRootGenerator (φ β)
  rw [hX]
  simp only [map_add, hcomm, hT₂, map_neg, neg_add]

/-- An orthogonal root in the same subspace as a root of maximal length
in that subspace is strongly orthogonal to it.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem isStronglyOrthogonal_of_rootLength_max_in_subspace
    (B : (P).RootPositiveForm ℤ) (U : Submodule ℝ (Module.Dual ℝ a)) (α β : a.root)
    (hmax : ∀ j, (P).root j ∈ U → B.rootLength j ≤ B.rootLength α)
    (hα : (P).root α ∈ U) (hβ : (P).root β ∈ U)
    (horth : (P).root β (IsKilling.coroot α.1) = 0) :
    (P).IsStronglyOrthogonal α β :=
  isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a B U.toAddSubgroup α β hmax hα hβ horth

set_option backward.isDefEq.respectTransparency false in
/-- For roots in the same subspace, the square of the compact adjoint of
a root of maximal length acts by minus one on the nonparallel,
nonorthogonal compact root generators.

Blueprint: unitary_shimura.self_centralizing_compact_root_span
-/
theorem compact_root_adjoint_sq_of_maximal_in_subspace
    (B : (P).RootPositiveForm ℤ) (U : Submodule ℝ (Module.Dual ℝ a)) (α β : a.root)
    (hmax : ∀ j, (P).root j ∈ U → B.rootLength j ≤ B.rootLength α)
    (hα : (P).root α ∈ U) (hβ : (P).root β ∈ U)
    (hp : (P).root β ≠ (P).root α) (hn : (P).root β ≠ -(P).root α)
    (horth : (P).root β (IsKilling.coroot α.1) ≠ 0)
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X)) :
    let Z := normalizedRootGenerator (φ α)
    let X := normalizedRootGenerator (φ β)
    ⁅Z, ⁅Z, X⁆⁆ = -X :=
  compact_root_adjoint_sq_of_maximal_in_addSubgroup a B U.toAddSubgroup α β hmax hα hβ
    hp hn horth ϑ ha φ hφ he hτ

end Langlands.RealCoveringGroups
