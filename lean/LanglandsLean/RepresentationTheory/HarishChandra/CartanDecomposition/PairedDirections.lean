import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.OrthogonalCompletion

/-! # The two expansions and the distinguished direction -/

noncomputable section

open scoped InnerProductSpace Classical
open Module NormedSpace

namespace Langlands.HarishChandra.Casimir

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (U W : Submodule ℝ V) (D : V →ₗ[ℝ] V)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1850000 in
/-- Complete the paired vectors by the kernel and pad the other family by zeros.

Blueprint: harish_chandra.paired_directions
-/
theorem paired_directions (hd : D.IsSymmetric)
    (hu : ∀ z ∈ U, D z ∈ W) (hw : ∀ v ∈ W, D v ∈ U)
    {H : V} (hH : H ∈ W) (hz : D H = 0) :
    ∃ (I : Type) (_ : Fintype I) (h : I) (Z X : I → V) (s : I → ℝ),
      (∀ i, Z i ∈ U) ∧
      (∀ i, Z i ≠ 0 → ∀ j, ⟪Z i,Z j⟫_ℝ = if i = j then 1 else 0) ∧
      (∀ z ∈ U, ∑ i, ⟪Z i,z⟫_ℝ • Z i = z) ∧
      (∀ i, X i ∈ W) ∧ (∀ v ∈ W, ∑ i, ⟪X i,v⟫_ℝ • X i = v) ∧
      (∀ i, 0 ≤ s i) ∧ (∀ i, D (Z i) = -s i • X i) ∧ (∀ i, D (X i) = -s i • Z i) ∧
      (∀ i, s i = 0 → Z i = 0 ∨ X i = 0) ∧ X h = NormedSpace.normalize H := by
  obtain ⟨n,Z,X,s,hZ,horth,hex,hX,hs,h₁,h₂,h₀,_,_,hp⟩ := paired_spectrum U W D hd hu hw
  have hr (i) : X i ∈ D.range := by
    by_cases he : s i = 0
    · rw [h₀ i he]
      exact D.range.zero_mem
    have h : D (Z i) ∈ D.range := ⟨_,rfl⟩
    rw [h₁] at h
    exact (D.range.smul_mem_iff (neg_ne_zero.mpr he)).mp h
  obtain ⟨m,Y,_,hy,he⟩ := orthogonal_completion W D hd hH hz X hX hr hp
  let I := (Fin n ⊕ Fin m) ⊕ Unit
  let z : I → V := Sum.elim (Sum.elim Z 0) 0
  let x : I → V := Sum.elim (Sum.elim X Y) (fun _ ↦ NormedSpace.normalize H)
  let t : I → ℝ := Sum.elim (Sum.elim s 0) 0
  refine ⟨I,inferInstance,Sum.inr (),z,x,t,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · rintro ((i|j)|l)
    exacts [hZ i,U.zero_mem,U.zero_mem]
  · rintro ((i|j)|l) hi
    · rintro ((k|j)|l)
      · simpa [I,z] using (orthonormal_iff_ite.mp horth i k)
      · simp [I,z]
      · simp [I,z]
    · exact (hi rfl).elim
    · exact (hi rfl).elim
  · intro v hv
    simpa [I,Fintype.sum_sum_type,z] using hex v hv
  · rintro ((i|j)|l)
    exacts [hX i,(hy j).1,W.smul_mem _ hH]
  · intro v hv
    simpa [I,Fintype.sum_sum_type,x] using he v hv
  · rintro ((i|j)|l)
    exacts [hs i,le_rfl,le_rfl]
  · rintro ((i|j)|l)
    · exact h₁ i
    · simp [z,t]
    · simp [z,t]
  · rintro ((i|j)|l)
    · exact h₂ i
    · simpa [x,t] using (hy j).2.1
    · simp [x,t,NormedSpace.normalize,hz]
  · rintro ((i|j)|l) ht
    exacts [Or.inr (h₀ i ht),Or.inl rfl,Or.inl rfl]

end Langlands.HarishChandra.Casimir
