import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanWeights

/-!
# Generalized root spaces and the original Cartan equivalence

The ambient Lie equivalence conjugates the defining shifted adjoint
powers. Its restriction to the original Cartans therefore transports
the original generalized root spaces and their positive sums.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section Powers

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L]
  [LieRing M] [LieAlgebra ℝ M]

/-- The original ambient Lie equivalence conjugates every shifted
adjoint power, with its actual value on the original vector.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem lieEquiv_shiftedAdjoint_pow (e : L ≃ₗ⁅ℝ⁆ M)
    (X Y : L) (c : ℝ) (k : ℕ) :
    e (((LieAlgebra.ad ℝ L X - c • (1 : Module.End ℝ L)) ^ k) Y) =
      ((LieAlgebra.ad ℝ M (e X) - c • (1 : Module.End ℝ M)) ^ k) (e Y) := by
  induction k with
  | zero => rfl
  | succ k hk =>
    simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, LieAlgebra.ad_apply,
      map_sub, e.map_lie, map_smul, hk]

set_option backward.isDefEq.respectTransparency false in
/-- Membership in the original generalized root space is transported
through the actual original ambient and Cartan Lie equivalences.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem rootSpace_mem_iff_of_lieEquiv
    (e : L ≃ₗ⁅ℝ⁆ M) (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (χ : b → ℝ) (Y : L) :
    Y ∈ rootSpace a (fun X ↦ χ ((e.ofSubalgebras a b hmap) X)) ↔
      e Y ∈ rootSpace b χ := by
  let f := e.ofSubalgebras a b hmap
  rw [mem_genWeightSpace, mem_genWeightSpace]
  constructor
  · intro h X
    obtain ⟨k, hk⟩ := h (f.symm X)
    change (((LieAlgebra.ad ℝ L ((f.symm X : a) : L) -
      χ (f (f.symm X)) • (1 : Module.End ℝ L)) ^ k) Y) = 0 at hk
    rw [f.apply_symm_apply] at hk
    refine ⟨k, ?_⟩
    change (((LieAlgebra.ad ℝ M (X : M) - χ X • (1 : Module.End ℝ M)) ^ k) (e Y)) = 0
    have he := lieEquiv_shiftedAdjoint_pow e ((f.symm X : a) : L) Y (χ X) k
    have hfX : e (((f.symm X : a) : L)) = (X : M) :=
      congrArg Subtype.val (f.apply_symm_apply X)
    rw [hfX, hk, map_zero] at he
    exact he.symm
  · intro h X
    obtain ⟨k, hk⟩ := h (f X)
    change (((LieAlgebra.ad ℝ M (e (X : L)) -
      χ (f X) • (1 : Module.End ℝ M)) ^ k) (e Y)) = 0 at hk
    refine ⟨k, ?_⟩
    change (((LieAlgebra.ad ℝ L (X : L) - χ (f X) • (1 : Module.End ℝ L)) ^ k) Y) = 0
    apply e.injective
    have he := lieEquiv_shiftedAdjoint_pow e (X : L) Y (χ (f X)) k
    exact he.trans (hk.trans e.map_zero.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The actual linear image of each original generalized root space.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem rootSpace_map_of_lieEquiv
    (e : L ≃ₗ⁅ℝ⁆ M) (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ M)
    [LieRing.IsNilpotent a] [LieRing.IsNilpotent b]
    (hmap : a.map e.toLieHom = b) (χ : b → ℝ) :
    ((rootSpace a (fun X ↦ χ ((e.ofSubalgebras a b hmap) X))).toSubmodule.map
        e.toLinearEquiv.toLinearMap) = (rootSpace b χ).toSubmodule := by
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (rootSpace_mem_iff_of_lieEquiv e a b hmap χ X).mp hX
  · intro hY
    change Y ∈ rootSpace b χ at hY
    refine ⟨e.symm Y, ?_, e.apply_symm_apply Y⟩
    apply (rootSpace_mem_iff_of_lieEquiv e a b hmap χ (e.symm Y)).mpr
    rw [e.apply_symm_apply]
    exact hY

end Powers

section Roots

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℝ M]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The original Cartan map determines a bijection of the original
nonzero root sets, retaining the pointwise functional and root-space
identities on those original Lie algebras.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_rootEquiv_of_cartan_map
    (e : L ≃ₗ⁅ℝ⁆ M) (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ M)
    [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (hmap : a.map e.toLieHom = b) :
    ∃ q : a.root ≃ b.root,
      (∀ α X, (q α).1 ((e.ofSubalgebras a b hmap) X) = α.1 X) ∧
      ∀ α, ((rootSpace a (α.1 : a → ℝ)).toSubmodule.map
        e.toLinearEquiv.toLinearMap) = (rootSpace b ((q α).1 : b → ℝ)).toSubmodule := by
  classical
  let f := e.ofSubalgebras a b hmap
  have hforward (α : a.root) :
      rootSpace b (fun X ↦ α.1 (f.symm X)) ≠ ⊥ := by
    obtain ⟨Y, hY, hYn⟩ := α.1.exists_ne_zero
    change Y ∈ rootSpace a (α.1 : a → ℝ) at hY
    intro hb
    have hmem : e Y ∈ rootSpace b (fun X ↦ α.1 (f.symm X)) :=
      (rootSpace_mem_iff_of_lieEquiv e a b hmap _ Y).mp
        (by
          change Y ∈ rootSpace a (fun X ↦ α.1 (f.symm (f X)))
          have heq : (fun X : a ↦ α.1 (f.symm (f X))) = (α.1 : a → ℝ) := by
            funext X
            rw [f.symm_apply_apply]
          rw [heq]
          exact hY)
    have hzero : e Y = 0 := by simpa only [hb, LieSubmodule.mem_bot] using hmem
    exact hYn (e.injective (hzero.trans e.map_zero.symm))
  let qf (α : a.root) : b.root :=
    ⟨⟨fun X ↦ α.1 (f.symm X), hforward α⟩, by
      simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hz
      apply a.isNonZero_coe_root α
      funext X
      have hv := congrFun hz (f X)
      change α.1 (f.symm (f X)) = 0 at hv
      rwa [f.symm_apply_apply] at hv⟩
  have hqf (α : a.root) (X : a) : (qf α).1 (f X) = α.1 X := by
    change α.1 (f.symm (f X)) = α.1 X
    rw [f.symm_apply_apply]
  have hqi : Function.Injective qf := by
    intro α β h
    apply Subtype.ext
    apply Weight.ext
    intro X
    rw [← hqf α X, ← hqf β X, h]
  have hqs : Function.Surjective qf := by
    intro β
    have hn : rootSpace a (fun X ↦ β.1 (f X)) ≠ ⊥ := by
      obtain ⟨Y, hY, hYn⟩ := β.1.exists_ne_zero
      intro hb
      have hm := (rootSpace_mem_iff_of_lieEquiv e a b hmap (β.1 : b → ℝ)
        (e.symm Y)).mpr (by simpa only [e.apply_symm_apply] using hY)
      change e.symm Y ∈ rootSpace a (fun X ↦ β.1 (f X)) at hm
      have hz : e.symm Y = 0 := by simpa only [hb, LieSubmodule.mem_bot] using hm
      exact hYn (by simpa only [e.apply_symm_apply, map_zero] using congrArg e hz)
    let α : a.root := ⟨⟨fun X ↦ β.1 (f X), hn⟩, by
      simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hz
      apply b.isNonZero_coe_root β
      funext X
      have hv := congrFun hz (f.symm X)
      change β.1 (f (f.symm X)) = 0 at hv
      rwa [f.apply_symm_apply] at hv⟩
    refine ⟨α, ?_⟩
    apply Subtype.ext
    apply Weight.ext
    intro X
    change β.1 (f (f.symm X)) = β.1 X
    rw [f.apply_symm_apply]
  let q := Equiv.ofBijective qf ⟨hqi, hqs⟩
  refine ⟨q, hqf, ?_⟩
  intro α
  have heq : (fun X ↦ (q α).1 (f X)) = (α.1 : a → ℝ) := funext (hqf α)
  rw [← heq]
  exact rootSpace_map_of_lieEquiv e a b hmap _

set_option backward.isDefEq.respectTransparency false in
/-- The actual Cartan map transports the full original positive-root
sum for the same original Cartan direction.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem positiveRootSpaceSum_map_of_lieEquiv
    (e : L ≃ₗ⁅ℝ⁆ M) (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ M)
    [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (hmap : a.map e.toLieHom = b) (H : a) :
    (a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < α.1 H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)).map e.toLinearEquiv.toLinearMap =
    b.toSubmodule ⊔ (⨆ β : {β : b.root // 0 < β.1 ((e.ofSubalgebras a b hmap) H)},
      (rootSpace b (β.1.1 : b → ℝ)).toSubmodule) := by
  obtain ⟨q, hq, hspace⟩ := exists_original_rootEquiv_of_cartan_map e a b hmap
  have hcartan : a.toSubmodule.map e.toLinearEquiv.toLinearMap = b.toSubmodule :=
    congrArg LieSubalgebra.toSubmodule hmap
  rw [Submodule.map_sup, hcartan, Submodule.map_iSup]
  congr 1
  apply le_antisymm
  · refine iSup_le fun α ↦ ?_
    rw [hspace α.1]
    exact le_iSup_of_le ⟨q α.1, by rw [hq]; exact α.property⟩ le_rfl
  · refine iSup_le fun β ↦ ?_
    let α := q.symm β.1
    have hα : 0 < α.1 H := by
      have h := hq α H
      rw [q.apply_symm_apply] at h
      exact h ▸ β.property
    have h := hspace α
    rw [q.apply_symm_apply] at h
    exact le_iSup_of_le ⟨α, hα⟩ h.ge

end Roots

end Langlands.RealCoveringGroups
