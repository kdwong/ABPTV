import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.SymmetricPowerPolarization

/-!
# Homogeneous restriction from triangular weight sums

Orbit sums of powers of a lattice span the invariant symmetric tensors.
Weyl-stable weight sums with a highest weight and lower remaining
dominant weights generate those orbit sums by induction.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- Invariant symmetric tensors belong to the span of the finite sums of translates of the lattice powers.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem mem_span_symmetricPower_average_diagonal
    {I V Γ : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V] [Fintype Γ] [Nonempty Γ]
    (L : Submodule ℤ V) (b : Module.Basis I ℂ V) (hb : ∀ i, b i ∈ L) (n : ℕ)
    (A : Γ → Sym[ℂ]^n V →ₗ[ℂ] Sym[ℂ]^n V)
    (s : Sym[ℂ]^n V) (hs : ∀ w, A w s = s) :
    s ∈ Submodule.span ℂ (Set.range fun x : L ↦
      ∑ w : Γ, A w (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ (x : V)))) := by
  classical
  let P : Submodule ℂ (Sym[ℂ]^n V) := Submodule.span ℂ (Set.range fun x : L ↦
    ∑ w : Γ, A w (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ (x : V))))
  let B : Sym[ℂ]^n V →ₗ[ℂ] Sym[ℂ]^n V := ∑ w : Γ, A w
  have hB (x : Sym[ℂ]^n V) : B x = ∑ w : Γ, A w x := by
    simp only [B, LinearMap.sum_apply]
  have he : B s = (Fintype.card Γ : ℂ) • s := by
    rw [hB]
    simp only [hs, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hmem : B s ∈ P := by
    have hle : Submodule.span ℂ {u : Sym[ℂ]^n V | ∃ x ∈ L,
        u = SymmetricPower.tprod ℂ (fun _ : Fin n ↦ x)} ≤ P.comap B := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change B (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ x)) ∈ P
      rw [hB]
      exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    rw [span_symmetricPower_diagonal_of_integer_submodule L b hb n] at hle
    exact hle Submodule.mem_top
  have hm := P.smul_mem (Fintype.card Γ : ℂ)⁻¹ hmem
  rwa [he, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul] at hm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Triangular sums of powers of weights yield all orbit sums of the chosen representatives.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem mem_orbitSum_of_triangular_weight_sums
    {W X S D : Type*} [Group W] [Fintype W] [MulAction W X]
    [AddCommGroup S] [Module ℂ S]
    (p : X → S)
    (repr : D → X) (height : D → ℕ) (M : Submodule ℂ S)
    (h : ∀ d, ∃ (I : Type*) (inst : Fintype I) (weights : I → X) (dom : I → D),
      let := inst
      (∑ i, p (weights i)) ∈ M ∧
      (∀ w : W, ∃ e : Equiv.Perm I, ∀ i, w • weights i = weights (e i)) ∧
      (∀ i, ∃ w : W, w • repr (dom i) = weights i) ∧
      (∀ i, dom i = d ∨ height (dom i) < height d) ∧ ∃ i, dom i = d) :
    ∀ d, (∑ w : W, p (w • repr d)) ∈ M := by
  classical
  let O (x : X) : S := ∑ w : W, p (w • x)
  have hO (w : W) (x : X) : O (w • x) = O x := by
    exact Fintype.sum_equiv (Equiv.mulRight w) _ _ (fun u ↦ by
      change p (u • w • x) = p ((u * w) • x)
      rw [mul_smul])
  intro d
  refine (measure height).wf.induction (C := fun e ↦ O (repr e) ∈ M) d ?_
  intro d ih
  obtain ⟨I, inst, weights, dom, hm, hstable, horbit, hheight, i₀, hi₀⟩ := h d
  let := inst
  have hsum : (∑ i, O (repr (dom i))) ∈ M := by
    have hsum_eq : (∑ i, O (repr (dom i))) = (Fintype.card W : ℂ) • ∑ i, p (weights i) := by
      calc
        (∑ i, O (repr (dom i))) = ∑ i, O (weights i) := by
          apply Finset.sum_congr rfl
          intro i _
          obtain ⟨w, hw⟩ := horbit i
          rw [← hw, hO]
        _ = ∑ w : W, ∑ i, p (w • weights i) := Finset.sum_comm
        _ = ∑ _ : W, ∑ i, p (weights i) := by
          apply Finset.sum_congr rfl
          intro w _
          obtain ⟨e, he⟩ := hstable w
          exact Fintype.sum_equiv e _ _ (fun i ↦ congrArg p (he i))
        _ = (Fintype.card W : ℂ) • ∑ i, p (weights i) := by
          rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    exact hsum_eq.symm ▸ M.smul_mem _ hm
  let same : Finset I := Finset.univ.filter (fun i ↦ dom i = d)
  let lower : Finset I := Finset.univ.filter (fun i ↦ dom i ≠ d)
  have hsplit : (∑ i ∈ same, O (repr (dom i))) + ∑ i ∈ lower, O (repr (dom i)) =
      ∑ i, O (repr (dom i)) :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ dom i = d) (fun i ↦ O (repr (dom i)))
  have hlower : (∑ i ∈ lower, O (repr (dom i))) ∈ M := by
    apply M.sum_mem
    intro i hi
    exact ih (dom i) ((hheight i).resolve_left (Finset.mem_filter.mp hi).2)
  have hsame : (∑ i ∈ same, O (repr (dom i))) = (same.card : ℂ) • O (repr d) := by
    calc
      _ = ∑ _ ∈ same, O (repr d) := Finset.sum_congr rfl (fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2])
      _ = _ := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hcard : (same.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩)
  rw [← hsplit, hsame] at hsum
  have hh := M.smul_mem (same.card : ℂ)⁻¹ (M.sub_mem hsum hlower)
  rwa [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hcard, one_smul] at hh

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- If the triangular weight sums have invariant lifts, then every invariant symmetric tensor has an invariant lift.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_symmetricPower_invariant_lift_of_triangular_weight_sums
    {W V U G D J : Type*} [Group W] [Fintype W] [MulAction W V]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [Fintype J]
    (n : ℕ)
    (A : U →ₗ[ℂ] Sym[ℂ]^n V) (B : G → Module.End ℂ U)
    (L : Submodule ℤ V) (basis : Module.Basis J ℂ V) (hb : ∀ j, basis j ∈ L)
    (R : W → Module.End ℂ (Sym[ℂ]^n V))
    (hR : ∀ w (x : V), R w (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ x)) =
      SymmetricPower.tprod ℂ (fun _ : Fin n ↦ w • x))
    (repr : D → V) (height : D → ℕ)
    (hdom : ∀ x ∈ L, ∃ (d : D) (w : W), x = w • repr d)
    (h : ∀ d, ∃ (I : Type*) (inst : Fintype I) (weights : I → V) (dom : I → D),
      let := inst
      (∃ a, A a = ∑ i, SymmetricPower.tprod ℂ (fun _ : Fin n ↦ weights i) ∧ ∀ z, B z a = 0) ∧
      (∀ w : W, ∃ e : Equiv.Perm I, ∀ i, w • weights i = weights (e i)) ∧
      (∀ i, ∃ w : W, w • repr (dom i) = weights i) ∧
      (∀ i, dom i = d ∨ height (dom i) < height d) ∧ ∃ i, dom i = d)
    (s : Sym[ℂ]^n V) (hs : ∀ w, R w s = s) :
    ∃ a, A a = s ∧ ∀ z, B z a = 0 := by
  classical
  let p (x : V) := SymmetricPower.tprod ℂ (fun _ : Fin n ↦ x)
  let N : Submodule ℂ U := ⨅ z, LinearMap.ker (B z)
  let M := N.map A
  have hN (a : U) : a ∈ N ↔ ∀ z, B z a = 0 := by
    simp only [N, Submodule.mem_iInf, LinearMap.mem_ker]
  have hM : ∀ d, (∑ w : W, p (w • repr d)) ∈ M := by
    apply mem_orbitSum_of_triangular_weight_sums p repr height M
    intro d
    obtain ⟨I, inst, weights, dom, ⟨a, ha, hzero⟩, hstable, horbit, hheight, hmax⟩ := h d
    exact ⟨I, inst, weights, dom, ⟨a, (hN a).mpr hzero, ha⟩, hstable, horbit, hheight, hmax⟩
  have hspan := mem_span_symmetricPower_average_diagonal L basis hb n R s hs
  have hle : Submodule.span ℂ (Set.range fun x : L ↦ ∑ w : W, R w (p x)) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨d, w, he⟩ := hdom x x.property
    change (∑ u : W, R u (p (x : V))) ∈ M
    have heq : (∑ u : W, R u (p (x : V))) = ∑ u : W, p (u • w • repr d) := by
      apply Finset.sum_congr rfl
      intro u _
      exact (hR u x).trans (congrArg (fun y ↦ p (u • y)) he)
    rw [heq]
    have hsum : (∑ u : W, p (u • w • repr d)) = ∑ u : W, p (u • repr d) :=
      Fintype.sum_equiv (Equiv.mulRight w) _ _ (fun u ↦ by
        change p (u • w • repr d) = p ((u * w) • repr d)
        rw [mul_smul])
    rw [hsum]
    exact hM d
  obtain ⟨a, ha, he⟩ := hle hspan
  exact ⟨a, he, (hN a).mp ha⟩

end Langlands.RealCoveringGroups
