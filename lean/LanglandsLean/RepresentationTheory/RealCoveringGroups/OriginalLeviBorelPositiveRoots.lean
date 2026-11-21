import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots

/-! # The intrinsic positive-root decomposition of the original Levi Borel -/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The original Borel intersection image yields the positive-root
decomposition in the intrinsic Levi Lie algebra.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem leviBorel_eq_cartan_sup_positiveRootSpaces
    {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J] [FiniteDimensional ℝ J]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ) (d : J →ₗ⁅ℝ⁆ L) (hdi : Function.Injective d)
    (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)
    (b : LieSubalgebra ℝ J) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b J]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ x : b, d (x : J) = (e x : L))
    (H : a) (hH : ∀ α : a.root, α.1 H ≠ 0)
    (B : LieSubalgebra ℝ L) (hB : B.toSubmodule = a.toSubmodule ⊔
      ⨆ α : {α : a.root // 0 < α.1 H}, (rootSpace a α.1.1).toSubmodule)
    (P : Submodule ℝ J)
    (hP : P.map d.toLinearMap = (B ⊓ imaginaryParameterCentralizer a ν).toSubmodule) :
    P = b.toSubmodule ⊔
      ⨆ β : {β : b.root // 0 < β.1 (e.symm H)}, (rootSpace b β.1.1).toSubmodule := by
  classical
  obtain ⟨r, hr, hspace⟩ := exists_rootEquiv_imaginaryParameterLevi a ν d hdi hd b e he
  have hpos (i : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}) :
      (r i).1 (e.symm H) = i.1.1 H := (hr i _).trans (congrArg i.1.1 (e.apply_symm_apply H))
  have hcartan : b.toSubmodule.map d.toLinearMap = a.toSubmodule := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (he ⟨y, hy⟩).symm ▸ (e ⟨y, hy⟩).property
    · intro hx
      let y := e.symm ⟨x, hx⟩
      exact ⟨y, y.property, (he y).trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))⟩
  have hroot (i : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}) :
      ((rootSpace b (r i).1).toSubmodule).map d.toLinearMap =
        (rootSpace a i.1.1).toSubmodule := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hspace i y).mpr hy
    · intro hx
      have hmem : x ∈ d.toLinearMap.range := by
        rw [hd]
        exact (rootSpace_le_imaginaryParameterCentralizer_iff a ν i.1.1
          (a.isNonZero_coe_root i.1)).mpr i.2 hx
      obtain ⟨y, hy⟩ := hmem
      exact ⟨y, (hspace i y).mp (hy.symm ▸ hx), hy⟩
  have hi : Function.Injective d.toLinearMap := hdi
  apply LinearMap.map_injective (LinearMap.ker_eq_bot.mpr hi)
  rw [hP, Submodule.map_sup, Submodule.map_iSup, hcartan,
    borel_inf_imaginaryParameterCentralizer_toSubmodule a ν H hH B hB]
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro i
    let j : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0} := ⟨i.1, i.2.2⟩
    let k : {β : b.root // 0 < β.1 (e.symm H)} := ⟨r j, (hpos j).symm ▸ i.2.1⟩
    rw [← hroot j]
    exact le_iSup (fun β : {β : b.root // 0 < β.1 (e.symm H)} ↦
      (rootSpace b β.1.1).toSubmodule.map d.toLinearMap) k
  · apply iSup_le
    intro k
    let j := r.symm k.1
    have hj : r j = k.1 := r.apply_symm_apply k.1
    have hp : 0 < j.1.1 H := by rw [← hpos j, hj]; exact k.2
    let i : {α : a.root // 0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0} :=
      ⟨j.1, hp, j.2⟩
    rw [← hj, hroot j]
    exact le_iSup (fun α : {α : a.root // 0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0} ↦
      (rootSpace a α.1.1).toSubmodule) i

end Langlands.RealCoveringGroups
