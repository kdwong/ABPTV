import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantHermitianForms
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteIndexSemisimplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Unitarity and finite-index restriction

The home entry is `unitary_shimura.linear_pseudospherical_types`.
Given an equivariant projection to a nonzero unitarizable summand of
the restricted representation, the sum of its pulled-back forms over
the cosets is positive definite by irreducibility.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- An irreducible pair of compatible group and Lie algebra actions is
unitarizable if the restriction to a finite-index subgroup admits a
nonzero equivariant map into a unitarizable pair of actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizable_of_finiteIndex_equivariant_map
    (H : Subgroup K) [Finite (K ⧸ H)]
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (adj : K → L → L)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V,
      (∀ k v, v ∈ S → ρ k v ∈ S) → (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (ρ' : Representation ℂ H W) (σ' : L →ₗ⁅ℝ⁆ Module.End ℂ W)
    (P : V →ₗ[ℂ] W) (hP : P ≠ 0)
    (hPK : ∀ k : H, ∀ v, P (ρ k v) = ρ' k (P v))
    (hPL : ∀ X v, P (σ X v) = σ' X (P v))
    (hU : IsUnitarizable ρ' σ') :
    IsUnitarizable ρ σ := by
  classical
  let := Fintype.ofFinite (K ⧸ H)
  obtain ⟨b, hb, hpos⟩ := (isUnitarizable_iff ρ' σ').mp hU
  let pull (k : K) := P.comp (ρ k⁻¹)
  let form (k : K) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun v w ↦ b (pull k v) (pull k w))
      (fun v w u ↦ by simp)
      (fun a v w ↦ by simp)
      (fun v w u ↦ by simp)
      (fun a v w ↦ by simp)
  have hform (k : K) (v w : V) : form k v w = b (pull k v) (pull k w) := rfl
  have hcoset (x y : K) (hxy : QuotientGroup.leftRel H x y) : form x = form y := by
    let a : H := ⟨x⁻¹ * y, (QuotientGroup.leftRel_apply).mp hxy⟩
    have hy : y = x * (a : K) := by simp [a]
    have he (v : V) : pull y v = ρ' a⁻¹ (pull x v) := by
      change P (ρ y⁻¹ v) = ρ' a⁻¹ (P (ρ x⁻¹ v))
      rw [hy, mul_inv_rev, map_mul, Module.End.mul_apply]
      exact hPK a⁻¹ _
    ext v w
    rw [hform, hform, he, he, hb.2.1]
  let c : K ⧸ H → (V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :=
    Quotient.lift form hcoset
  let s := ∑ q : K ⧸ H, c q
  have hsum (v w : V) : s v w = ∑ q : K ⧸ H, c q v w := by
    simp [s, LinearMap.sum_apply]
  have hzero : (⨅ k : K, (P.comp (ρ k)).ker) = ⊥ := by
    let N := ⨅ k : K, (P.comp (ρ k)).ker
    have hmem (v : V) : v ∈ N ↔ ∀ k : K, P (ρ k v) = 0 := by
      simp [N, Submodule.mem_iInf, LinearMap.mem_ker]
    refine (hirr N ?_ ?_).resolve_right ?_
    · intro k v hv
      apply (hmem _).mpr
      intro t
      simpa only [map_mul, Module.End.mul_apply] using (hmem v).mp hv (t * k)
    · intro X v hv
      apply (hmem _).mpr
      intro t
      rw [hcov, hPL, (hmem v).mp hv t, map_zero]
    · intro ht
      apply hP
      ext v
      have hv : v ∈ N := ht ▸ Submodule.mem_top
      simpa using (hmem v).mp hv 1
  apply (isUnitarizable_iff ρ σ).mpr
  refine ⟨s, ⟨⟨?_⟩, ?_, ?_⟩, ?_⟩
  · intro v w
    rw [hsum, hsum, map_sum]
    apply Finset.sum_congr rfl
    intro q _
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    change star (form k v w) = form k w v
    rw [hform, hform]
    exact hb.1.eq _ _
  · intro k v w
    rw [hsum, hsum]
    let e : (K ⧸ H) ≃ (K ⧸ H) := MulAction.toPerm (k⁻¹ : K)
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans (Equiv.sum_comp e _)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change form a (ρ k v) (ρ k w) = form (k⁻¹ * a) v w
    simp only [hform, pull, LinearMap.comp_apply, mul_inv_rev, inv_inv,
      map_mul, Module.End.mul_apply]
  · intro X v w
    rw [hsum, hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro q _
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    change form k (σ X v) w + form k v (σ X w) = 0
    simp only [hform, pull, LinearMap.comp_apply, hcov, hPL]
    exact hb.2.2 _ _ _
  · intro v hv
    have hv' : ∃ k : K, P (ρ k v) ≠ 0 := by
      by_contra! hc
      have hm : v ∈ ⨅ k : K, (P.comp (ρ k)).ker := by
        simpa [Submodule.mem_iInf, LinearMap.mem_ker] using hc
      exact hv (by simpa only [hzero, Submodule.mem_bot] using hm)
    obtain ⟨k, hk⟩ := hv'
    rw [hsum, Complex.re_sum]
    apply Finset.sum_pos' ?_ ⟨QuotientGroup.mk k⁻¹, Finset.mem_univ _, ?_⟩
    · intro q _
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      change 0 ≤ (form a v v).re
      rw [hform]
      by_cases h : pull a v = 0
      · simp [h]
      · exact (hpos _ h).le
    · change 0 < (form k⁻¹ v v).re
      rw [hform]
      apply hpos
      simpa [pull] using hk

/-- In the finite-index setting, unitarity of an irreducible pair of
actions is equivalent to unitarity of a nonzero equivariant summand
of its restriction. The inclusion and projection are required to
intertwine both actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizable_iff_of_finiteIndex_equivariant_summand
    (H : Subgroup K) [Finite (K ⧸ H)]
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (adj : K → L → L)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V,
      (∀ k v, v ∈ S → ρ k v ∈ S) → (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (ρ' : Representation ℂ H W) (σ' : L →ₗ⁅ℝ⁆ Module.End ℂ W)
    (P : V →ₗ[ℂ] W) (hP : P ≠ 0)
    (hPK : ∀ k : H, ∀ v, P (ρ k v) = ρ' k (P v))
    (hPL : ∀ X v, P (σ X v) = σ' X (P v))
    (j : W →ₗ[ℂ] V) (hj : Function.Injective j)
    (hjK : ∀ k : H, ∀ w, j (ρ' k w) = ρ k (j w))
    (hjL : ∀ X w, j (σ' X w) = σ X (j w)) :
    IsUnitarizable ρ σ ↔ IsUnitarizable ρ' σ' := by
  refine ⟨?_, isUnitarizable_of_finiteIndex_equivariant_map H ρ σ adj hcov hirr ρ' σ'
    P hP hPK hPL⟩
  intro hU
  obtain ⟨b, hb, hpos⟩ := (isUnitarizable_iff ρ σ).mp hU
  let f : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ b (j v) (j w))
      (fun v w u ↦ by simp) (fun a v w ↦ by simp)
      (fun v w u ↦ by simp) (fun a v w ↦ by simp)
  have hf (v w : W) : f v w = b (j v) (j w) := rfl
  apply (isUnitarizable_iff ρ' σ').mpr
  refine ⟨f, ⟨⟨fun v w ↦ hb.1.eq (j v) (j w)⟩, ?_, ?_⟩, ?_⟩
  · intro k v w
    simp only [hf, hjK, hb.2.1]
  · intro X v w
    simp only [hf, hjL, hb.2.2]
  · intro v hv
    exact hpos _ (fun hz ↦ hv (hj (hz.trans (j.map_zero).symm)))

/-- Pullback along a surjective group homomorphism preserves and reflects
unitarizability when the real Lie algebra action is identified.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizable_comp_iff_of_surjective {K' : Type*} [Group K']
    (f : K' →* K) (hf : Function.Surjective f)
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) :
    IsUnitarizable (ρ.comp f) σ ↔ IsUnitarizable ρ σ := by
  constructor
  · rintro ⟨b, hbK, hbL⟩
    refine ⟨b, fun k v w ↦ ?_, hbL⟩
    obtain ⟨k', rfl⟩ := hf k
    exact hbK k' v w
  · rintro ⟨b, hbK, hbL⟩
    exact ⟨b, fun k v w ↦ hbK (f k) v w, hbL⟩

/-- If the kernel acts trivially, the compact action descends along the
surjection and preserves unitarizability for the same Lie algebra action. -/
theorem exists_descendedCompactAction_unitarizable_iff {K' : Type*} [Group K']
    (f : K' →* K) (hf : Function.Surjective f)
    (ρ : Representation ℂ K' V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hker : ∀ z : f.ker, ρ z.val = 1) :
    ∃ π : Representation ℂ K V, π.comp f = ρ ∧
      (IsUnitarizable ρ σ ↔ IsUnitarizable π σ) := by
  let : Representation.IsTrivial (ρ.comp f.ker.subtype) := ⟨hker⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let π := (ρ.ofQuotient f.ker).comp e.symm.toMonoidHom
  have he : π.comp f = ρ := by
    ext g x
    change ρ.ofQuotient f.ker (e.symm (f g)) x = ρ g x
    rw [show e.symm (f g) = QuotientGroup.mk g from
      e.symm_apply_apply (QuotientGroup.mk g)]
    rfl
  exact ⟨π, he, by simpa only [he] using isUnitarizable_comp_iff_of_surjective f hf π σ⟩

/-- An irreducible compatible pair is unitarizable precisely when its
restriction to a subgroup of finite index is unitarizable.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizable_iff_comp_finiteIndex [Nontrivial V]
    (H : Subgroup K) [H.FiniteIndex]
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (adj : K → L → L)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V,
      (∀ k v, v ∈ S → ρ k v ∈ S) → (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤) :
    IsUnitarizable ρ σ ↔ IsUnitarizable (ρ.comp H.subtype) σ := by
  constructor
  · rintro ⟨b, hbK, hbL⟩
    exact ⟨b, fun k v w ↦ hbK k v w, hbL⟩
  · intro hU
    have hid : (LinearMap.id : V →ₗ[ℂ] V) ≠ 0 := by
      intro h
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (DFunLike.congr_fun h v)
    exact isUnitarizable_of_finiteIndex_equivariant_map H ρ σ adj hcov hirr
      (ρ.comp H.subtype) σ LinearMap.id hid (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hU

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Nontrivial V]

private theorem isSemisimpleModule_of_directSum_simple
    {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] {S : ι → Submodule R M}
    (e : M ≃ₗ[R] Π₀ i : ι, S i) (hS : ∀ i, IsSimpleModule R (S i)) :
    IsSemisimpleModule R M := by
  let (i : ι) : IsSimpleModule R (S i) := hS i
  exact IsSemisimpleModule.congr e

/-- For a finite-index restriction of an irreducible pair, unitarizability
is equivalent to unitarizability on any nonzero invariant subspace with
the restricted actions. The projection is furnished by semisimplicity.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizable_iff_of_finiteIndex_invariant_subspace
    (H : Subgroup K) [H.FiniteIndex]
    (ρ : Representation ℂ K V) (σ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (σ X v) =
      σ (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → realLieAction σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (W : Submodule ℂ V) [Nontrivial W]
    (ρW : Representation ℂ H W) (σW : L →ₗ⁅ℝ⁆ Module.End ℂ W)
    (hjK : ∀ (k : H) (w : W), (ρW k w : V) = ρ k w)
    (hjL : ∀ (X : L) (w : W), (σW X w : V) = realLieAction σ X w) :
    IsUnitarizable ρ (realLieAction σ) ↔ IsUnitarizable ρW σW := by
  let A := jointActionAlgebra (ρ.comp H.subtype) σ
  obtain ⟨n, S, hs, ⟨e⟩⟩ := exists_finite_simple_decomposition_of_finiteIndex ρ σ H
    (fun k ↦ TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k)) hcov
    (fun P hK hL ↦ hirr P hK (fun X ↦ hL (1 ⊗ₜ[ℝ] X)))
  let : IsSemisimpleModule A V := isSemisimpleModule_of_directSum_simple e hs
  have hWK (k : H) (v : V) (hv : v ∈ W) : ρ k v ∈ W := by
    rw [← hjK k ⟨v, hv⟩]
    exact (ρW k ⟨v, hv⟩).property
  have hWL (X : ℂ ⊗[ℝ] L) (v : V) (hv : v ∈ W) : σ X v ∈ W := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a X =>
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply]
      apply W.smul_mem
      change realLieAction σ X v ∈ W
      rw [← hjL X ⟨v, hv⟩]
      exact (σW X ⟨v, hv⟩).property
    | add X Y hX hY =>
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem hX hY
  obtain ⟨P, hP⟩ := (exists_jointActionSubmodule_iff (ρ.comp H.subtype) σ W).mpr ⟨hWK, hWL⟩
  obtain ⟨Q, hQ⟩ := exists_isCompl P
  let p := (P.projection Q hQ).restrictScalars ℂ
  have hp (v : V) : p v ∈ W := by
    rw [← hP]
    exact P.projection_apply_mem hQ v
  let q := p.codRestrict W hp
  have hq (w : W) : q w = w := by
    apply Subtype.ext
    apply P.projection_apply_of_mem_left hQ
    change (w : V) ∈ P.restrictScalars ℂ
    rw [hP]
    exact w.property
  have hn : q ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    intro hz
    exact hw ((hq w).symm.trans (by rw [hz, LinearMap.zero_apply]))
  have hcovR (k : K) (X : L) (v : V) :
      ρ k (realLieAction σ X v) = realLieAction σ (adj k X) (ρ k v) := by
    simpa only [realLieAction_apply, TensorProduct.map_tmul, LinearMap.id_apply] using
      hcov k (1 ⊗ₜ[ℝ] X) v
  apply isUnitarizable_iff_of_finiteIndex_equivariant_summand H ρ (realLieAction σ)
    (fun k X ↦ adj k X) hcovR hirr ρW σW q hn ?_ ?_ W.subtype Subtype.val_injective hjK hjL
  · intro k v
    apply Subtype.ext
    rw [hjK]
    exact (P.projection Q hQ).map_smul
      (⟨ρ k, Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)⟩ : A) v
  · intro X v
    apply Subtype.ext
    rw [hjL]
    exact (P.projection Q hQ).map_smul
      (⟨σ (1 ⊗ₜ[ℝ] X), Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩ : A) v

end Langlands.RealCoveringGroups
