import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCartanRootTrace

noncomputable section

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule

set_option backward.isDefEq.respectTransparency false in
/-- The trace on the split Cartan in the imaginary-parameter parabolic
is the positive radical root sum. The roots of the Levi contribute zero.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem trace_ad_eq_positive_imaginary_root_sum
    {P G : Type*}
    [LieRing P] [LieAlgebra ℝ P] [FiniteDimensional ℝ P]
    [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G] [IsKilling ℝ G]
    (a : LieSubalgebra ℝ G) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a G]
    (ν : a →ₗ[ℝ] ℂ) (f : P →ₗ⁅ℝ⁆ G) (hf : Function.Injective f)
    (hspan : f.toLinearMap.range =
      (a.toSubmodule ⊔ ⨆ α : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0},
        (rootSpace a α.1.1).toSubmodule) ⊔
      ⨆ α : {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im},
        (rootSpace a α.1.1).toSubmodule)
    (X : P) (hX : f X ∈ a) :
    let Q := {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im}
    letI : Fintype Q := Fintype.ofFinite _
    LinearMap.trace ℝ P (LieAlgebra.ad ℝ P X) = ∑ α : Q, α.1.1 ⟨f X, hX⟩ := by
  classical
  intro Q
  let t (α : a.root) := (ν (IsKilling.coroot α.1)).im
  let Z := {α : a.root // t α = 0}
  let R : Set a.root := {α | 0 ≤ t α}
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype Z := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  let V (α : a.root) := (rootSpace a α.1).toSubmodule
  have hZ (α : Z) : 0 ≤ t α.1 := le_of_eq α.property.symm
  have hQ (α : Q) : 0 ≤ t α.1 := le_of_lt α.property
  let z (α : Z) : R := ⟨α.1, hZ α⟩
  let q (α : Q) : R := ⟨α.1, hQ α⟩
  let u : Z ⊕ Q → R := Sum.elim z q
  have hu : Function.Bijective u := by
    constructor
    · intro i j hij
      have hv := congrArg Subtype.val hij
      cases i with
      | inl α =>
          cases j with
          | inl β => exact congrArg Sum.inl (Subtype.ext hv)
          | inr β =>
              have h := β.property
              change 0 < t β.1 at h
              rw [← show α.1 = β.1 from hv, α.property] at h
              exact (lt_irrefl 0 h).elim
      | inr α =>
          cases j with
          | inl β =>
              have h := α.property
              change 0 < t α.1 at h
              rw [show α.1 = β.1 from hv, β.property] at h
              exact (lt_irrefl 0 h).elim
          | inr β => exact congrArg Sum.inr (Subtype.ext hv)
    · intro α
      have hα : 0 ≤ t α.1 := α.property
      rcases eq_or_lt_of_le hα with h | h
      · exact ⟨Sum.inl ⟨α.1, h.symm⟩, Subtype.ext rfl⟩
      · exact ⟨Sum.inr ⟨α.1, h⟩, Subtype.ext rfl⟩
  have hs :
      (⨆ α : Z, V α.1) ⊔ (⨆ α : Q, V α.1) = ⨆ α : R, V α.1 := by
    apply le_antisymm
    · exact sup_le (iSup_le fun α ↦ le_iSup (fun β : R ↦ V β.1) (z α))
        (iSup_le fun α ↦ le_iSup (fun β : R ↦ V β.1) (q α))
    · refine iSup_le fun α ↦ ?_
      obtain ⟨i, rfl⟩ := hu.2 α
      cases i with
      | inl β => exact (le_iSup (fun j : Z ↦ V j.1) β).trans le_sup_left
      | inr β => exact (le_iSup (fun j : Q ↦ V j.1) β).trans le_sup_right
  have hr : f.toLinearMap.range = a.toSubmodule ⊔ ⨆ α : R, V α.1 := by
    rw [← hs, ← sup_assoc]
    exact hspan
  let Y : a := ⟨f X, hX⟩
  rw [trace_ad_eq_sum_selected_roots a R f hf hr X hX]
  let e : Z ⊕ Q ≃ R := Equiv.ofBijective u hu
  have he := Fintype.sum_equiv e (Sum.elim (fun α : Z ↦ α.1.1 Y) (fun α : Q ↦ α.1.1 Y))
    (fun α : R ↦ α.1.1 Y) (by intro i; cases i <;> rfl)
  rw [Fintype.sum_sum_type] at he
  simp only [Sum.elim_inl, Sum.elim_inr] at he
  rw [sum_roots_of_imaginary_parameter_zero a ν Y, zero_add] at he
  exact he.symm

end Langlands.RealCoveringGroups
