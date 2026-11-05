import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Semisimplicity under finite-index restriction -/

noncomputable section

namespace Langlands.RealCoveringGroups

private theorem isSemisimpleModule_of_iInf_coatoms_eq_bot
    {R W J : Type*} [Ring R] [AddCommGroup W] [Module R W] [Finite J]
    (Q : J → Submodule R W) (hQ : ∀ j, IsCoatom (Q j)) (h : (⨅ j, Q j) = ⊥) :
    IsSemisimpleModule R W := by
  let (j : J) : IsSimpleModule R (W ⧸ Q j) := isSimpleModule_iff_isCoatom.mpr (hQ j)
  let f : W →ₗ[R] (∀ j : J, W ⧸ Q j) := LinearMap.pi (fun j ↦ (Q j).mkQ)
  have hf : LinearMap.ker f = ⊥ := by simpa only [f, LinearMap.ker_pi, Submodule.ker_mkQ] using h
  exact IsSemisimpleModule.of_injective f (LinearMap.ker_eq_bot.mp hf)

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]

/-- The translate of a submodule under a group action normalizing the
algebra of operators is again a submodule for that algebra. -/
private def translateSubmodule (A : Subalgebra ℂ (Module.End ℂ V))
    (ρ : Representation ℂ K V) (hn : ∀ k (a : A), ρ k * a.1 * ρ k⁻¹ ∈ A)
    (k : K) (P : Submodule A V) : Submodule A V where
  carrier := {v | ρ k⁻¹ v ∈ P}
  zero_mem' := by simp
  add_mem' := fun hx hy ↦ by simpa only [Set.mem_ofPred_eq, map_add] using P.add_mem hx hy
  smul_mem' a v hv := by
    let b : A := ⟨ρ k⁻¹ * a.1 * ρ k, by simpa only [inv_inv] using hn k⁻¹ a⟩
    change ρ k⁻¹ (a.1 v) ∈ P
    have hb := P.smul_mem b hv
    change (ρ k⁻¹ * a.1 * ρ k) (ρ k⁻¹ v) ∈ P at hb
    have he : ρ k (ρ k⁻¹ v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simpa only [Module.End.mul_apply, he] using hb

private theorem mem_translateSubmodule (A : Subalgebra ℂ (Module.End ℂ V))
    (ρ : Representation ℂ K V) (hn : ∀ k (a : A), ρ k * a.1 * ρ k⁻¹ ∈ A)
    (k : K) (P : Submodule A V) (v : V) :
    v ∈ translateSubmodule A ρ hn k P ↔ ρ k⁻¹ v ∈ P := Iff.rfl

private def translateSubmoduleOrderIso (A : Subalgebra ℂ (Module.End ℂ V))
    (ρ : Representation ℂ K V) (hn : ∀ k (a : A), ρ k * a.1 * ρ k⁻¹ ∈ A)
    (k : K) : Submodule A V ≃o Submodule A V where
  toFun := translateSubmodule A ρ hn k
  invFun := translateSubmodule A ρ hn k⁻¹
  left_inv P := by
    ext v
    simp only [mem_translateSubmodule, inv_inv, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply]
  right_inv P := by
    ext v
    simp only [mem_translateSubmodule, inv_inv, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]
  map_rel_iff' := by
    intro P Q
    constructor
    · intro h v hv
      have he : ρ k⁻¹ (ρ k v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      have hh := h (show ρ k v ∈ translateSubmodule A ρ hn k P by
        simpa only [mem_translateSubmodule, he] using hv)
      change ρ k⁻¹ (ρ k v) ∈ Q at hh
      simpa only [mem_translateSubmodule, he] using hh
    · exact fun h _ hv ↦ h hv

private theorem finite_of_finiteIndex_normalizing_action
    (A : Subalgebra ℂ (Module.End ℂ V)) [Nontrivial V]
    (ρ : Representation ℂ K V) (H : Subgroup K) [Finite (K ⧸ H)]
    (hn : ∀ k (a : A), ρ k * a.1 * ρ k⁻¹ ∈ A)
    (hH : ∀ k : H, ρ (k : K) ∈ A)
    (hirr : ∀ P : Submodule A V,
      (∀ k v, v ∈ P → ρ k v ∈ P) → P = ⊥ ∨ P = ⊤) :
    Module.Finite A V := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S := Set.range fun q : K ⧸ H ↦ ρ q.out v
  let P := Submodule.span A S
  have horbit (k : K) : ρ k v ∈ P := by
    let q : K ⧸ H := QuotientGroup.mk k
    have hrel : q.out⁻¹ * k ∈ H :=
      (QuotientGroup.leftRel_apply).mp (Quotient.exact q.out_eq)
    let h : H := ⟨q.out⁻¹ * k, hrel⟩
    let a : A := ⟨ρ q.out * ρ h * ρ q.out⁻¹, hn q.out ⟨ρ h, hH h⟩⟩
    have hm : ρ q.out v ∈ P := Submodule.subset_span ⟨q, rfl⟩
    have ha := P.smul_mem a hm
    change (ρ q.out * ρ h * ρ q.out⁻¹) (ρ q.out v) ∈ P at ha
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul] at ha
    simpa [h, mul_assoc] using ha
  have htop : P = ⊤ := by
    refine (hirr P ?_).resolve_left ?_
    · intro k w hw
      refine Submodule.span_induction (p := fun x _ ↦ ρ k x ∈ P) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨q, rfl⟩
        simpa only [map_mul, Module.End.mul_apply] using horbit (k * q.out)
      · simp
      · intro x y _ _ hx hy
        rw [map_add]
        exact P.add_mem hx hy
      · intro a x _ hx
        have hm := P.smul_mem (⟨ρ k * a.1 * ρ k⁻¹, hn k a⟩ : A) hx
        change (ρ k * a.1 * ρ k⁻¹) (ρ k x) ∈ P at hm
        change ρ k (a.1 x) ∈ P
        have he : ρ k⁻¹ (ρ k x) = x := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        simpa only [Module.End.mul_apply, he] using hm
    · intro hbot
      have h := horbit 1
      simp only [hbot, map_one, Module.End.one_apply, Submodule.mem_bot] at h
      exact hv h
  exact ⟨Submodule.fg_def.mpr ⟨S, Set.finite_range _, htop⟩⟩

/-- Let a group normalize an algebra of operators and act irreducibly
together with it. If a finite-index subgroup acts through that algebra,
then any maximal proper submodule has finitely many translates, whose
simple quotients exhibit semisimplicity over the algebra.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isSemisimpleModule_of_finiteIndex_normalizing_action
    (A : Subalgebra ℂ (Module.End ℂ V)) [Nontrivial V]
    (ρ : Representation ℂ K V) (H : Subgroup K) [Finite (K ⧸ H)]
    (hn : ∀ k (a : A), ρ k * a.1 * ρ k⁻¹ ∈ A)
    (hH : ∀ k : H, ρ (k : K) ∈ A)
    (hirr : ∀ P : Submodule A V,
      (∀ k v, v ∈ P → ρ k v ∈ P) → P = ⊥ ∨ P = ⊤) :
    IsSemisimpleModule A V := by
  classical
  let := finite_of_finiteIndex_normalizing_action A ρ H hn hH hirr
  obtain ⟨P, hP⟩ := IsCoatomic.exists_coatom (α := Submodule A V)
  let T := translateSubmodule A ρ hn
  have hinv (h : H) (v : V) : ρ h v ∈ P ↔ v ∈ P := by
    constructor
    · intro hv
      have he := P.smul_mem (⟨ρ (h⁻¹ : H), hH h⁻¹⟩ : A) hv
      change ρ (h⁻¹ : H) (ρ h v) ∈ P at he
      simpa only [Subgroup.coe_inv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, Module.End.one_apply] using he
    · exact fun hv ↦ P.smul_mem (⟨ρ h, hH h⟩ : A) hv
  let Q : K ⧸ H → Submodule A V := Quotient.lift (fun k ↦ T k P) (by
    intro x y hxy
    let h : H := ⟨x⁻¹ * y, (QuotientGroup.leftRel_apply).mp hxy⟩
    have hy : y = x * (h : K) := by simp [h]
    ext v
    change ρ x⁻¹ v ∈ P ↔ ρ y⁻¹ v ∈ P
    rw [hy, mul_inv_rev, map_mul, Module.End.mul_apply]
    exact (hinv h⁻¹ _).symm)
  have hQ (k : K) : Q (QuotientGroup.mk k) = T k P := rfl
  let N := ⨅ q, Q q
  have hN (v : V) : v ∈ N ↔ ∀ k : K, ρ k⁻¹ v ∈ P := by
    change (v ∈ ⨅ q, Q q) ↔ _
    rw [Submodule.mem_iInf]
    constructor
    · intro h k
      exact h (QuotientGroup.mk k)
    · intro h q
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
      exact h k
  have hN0 : N = ⊥ := by
    refine (hirr N ?_).resolve_right ?_
    · intro k v hv
      apply (hN _).mpr
      intro t
      simpa only [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply] using
        (hN v).mp hv (k⁻¹ * t)
    · intro htop
      apply hP.ne_top
      refine top_unique fun v _ ↦ ?_
      have hv : v ∈ N := htop ▸ Submodule.mem_top
      simpa using (hN v).mp hv 1
  refine isSemisimpleModule_of_iInf_coatoms_eq_bot Q (fun q ↦ ?_) hN0
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  rw [hQ]
  exact ((translateSubmoduleOrderIso A ρ hn k).isCoatom_iff P).mpr hP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

private theorem conj_mem_jointActionAlgebra
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (H : Subgroup K) [H.Normal] (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (k : K) (a : jointActionAlgebra (ρ.comp H.subtype) σ) :
    ρ k * a.1 * ρ k⁻¹ ∈ jointActionAlgebra (ρ.comp H.subtype) σ := by
  let A := jointActionAlgebra (ρ.comp H.subtype) σ
  let u := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom k)
  let e := u.conjAlgEquiv ℂ
  have he (b : Module.End ℂ V) : e b = ρ k * b * ρ k⁻¹ := by
    rw [LinearEquiv.conjAlgEquiv_apply]
    have hi : u.symm.toLinearMap = ρ k⁻¹ := by
      change ↑((ρ.asGroupHom k)⁻¹) = ρ k⁻¹
      rw [← map_inv, Representation.asGroupHom_apply]
    rw [hi]
    ext v
    rfl
  have hle : A ≤ A.comap e.toAlgHom := by
    apply Algebra.adjoin_le
    intro b hb
    change e b ∈ A
    rw [he]
    rcases hb with ⟨h, rfl⟩ | ⟨X, rfl⟩
    · have hh := (inferInstance : H.Normal).conj_mem (h : K) h.property k
      have : ρ k * (ρ.comp H.subtype) h * ρ k⁻¹ =
          (ρ.comp H.subtype) ⟨k * (h : K) * k⁻¹, hh⟩ := by
        change ρ k * ρ h * ρ k⁻¹ = ρ (k * (h : K) * k⁻¹)
        simp only [map_mul]
      rw [this]
      exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)
    · have hc : ρ k * σ X * ρ k⁻¹ = σ (adj k X) := by
        ext v
        change ρ k (σ X (ρ k⁻¹ v)) = σ (adj k X) v
        have hi : ρ k (ρ k⁻¹ v) = v := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [hcov, hi]
      rw [hc]
      exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
  rw [← he]
  exact hle a.property

private theorem jointActionAlgebra_semisimple_and_finite_of_normal_finiteIndex [Nontrivial V]
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (H : Subgroup K) [H.Normal] [Finite (K ⧸ H)] (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V,
      (∀ k v, v ∈ S → ρ k v ∈ S) → (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤) :
    let A := jointActionAlgebra (ρ.comp H.subtype) σ
    IsSemisimpleModule A V ∧ Module.Finite A V := by
  let A := jointActionAlgebra (ρ.comp H.subtype) σ
  have hH (k : H) : ρ (k : K) ∈ A := Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)
  have hA (P : Submodule A V) (hP : ∀ k v, v ∈ P → ρ k v ∈ P) : P = ⊥ ∨ P = ⊤ := by
    have hL (X : g) (v : V) (hv : v ∈ P.restrictScalars ℂ) : σ X v ∈ P.restrictScalars ℂ :=
      P.smul_mem (⟨σ X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩ : A) hv
    rcases hirr (P.restrictScalars ℂ) hP hL with hb | ht
    · left
      ext v
      change v ∈ P.restrictScalars ℂ ↔ v ∈ (⊥ : Submodule ℂ V)
      rw [hb]
    · right
      ext v
      change v ∈ P.restrictScalars ℂ ↔ v ∈ (⊤ : Submodule ℂ V)
      rw [ht]
  let hn := conj_mem_jointActionAlgebra ρ σ H adj hcov
  exact ⟨isSemisimpleModule_of_finiteIndex_normalizing_action A ρ H hn hH hA,
    finite_of_finiteIndex_normalizing_action A ρ H hn hH hA⟩

open scoped BigOperators

/-- Averaging a projection over a finite coset space preserves its image and
makes it commute with the full subgroup action. It also preserves commutation
with the Lie algebra action when the two actions are compatible. -/
private theorem exists_invariant_projection_of_finiteIndex
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (H : Subgroup K) [Finite (K ⧸ H)] (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (S : Submodule ℂ V) (hS : ∀ k v, v ∈ S → ρ k v ∈ S)
    (p : Module.End ℂ V) (hp : LinearMap.IsProj S p)
    (hpK : ∀ (k : H) v, p (ρ k v) = ρ k (p v))
    (hpL : ∀ X v, p (σ X v) = σ X (p v)) :
    ∃ P : Module.End ℂ V, LinearMap.IsProj S P ∧
      (∀ k v, P (ρ k v) = ρ k (P v)) ∧ (∀ X v, P (σ X v) = σ X (P v)) := by
  classical
  let := Fintype.ofFinite (K ⧸ H)
  let C (k : K) : Module.End ℂ V := ρ k * p * ρ k⁻¹
  have he (k : K) (v : V) : C k v = ρ k (p (ρ k⁻¹ v)) := rfl
  have hinv (k : K) (v : V) : ρ k (ρ k⁻¹ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hcoset (x y : K) (hxy : QuotientGroup.leftRel H x y) : C x = C y := by
    let a : H := ⟨x⁻¹ * y, (QuotientGroup.leftRel_apply).mp hxy⟩
    have hy : y = x * (a : K) := by simp [a]
    ext v
    rw [he, he, hy, mul_inv_rev, map_mul ρ x (a : K), map_mul ρ (a : K)⁻¹ x⁻¹]
    simp only [Module.End.mul_apply]
    change ρ x (p (ρ x⁻¹ v)) = ρ x (ρ a (p (ρ (a⁻¹ : H) (ρ x⁻¹ v))))
    rw [hpK, Subgroup.coe_inv, hinv]
  let D : K ⧸ H → Module.End ℂ V := Quotient.lift C hcoset
  have hD (k : K) : D (QuotientGroup.mk k) = C k := rfl
  let c : ℂ := (Fintype.card (K ⧸ H) : ℂ)⁻¹
  let P := c • ∑ q : K ⧸ H, D q
  have hP (v : V) : P v = c • ∑ q : K ⧸ H, D q v := by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    rw [hP]
    apply S.smul_mem
    apply Submodule.sum_mem
    intro q _
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hD, he]
    exact hS k _ (hp.1 _)
  · intro v hv
    rw [hP]
    have hq (q : K ⧸ H) : D q v = v := by
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
      rw [hD, he, hp.map_id _ (hS k⁻¹ v hv), hinv]
    simp only [hq, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, c]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  · intro k v
    rw [hP, hP, map_smul, map_sum]
    congr 1
    let e : (K ⧸ H) ≃ (K ⧸ H) := MulAction.toPerm k⁻¹
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans (Equiv.sum_comp e _)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change C a (ρ k v) = ρ k (C (k⁻¹ * a) v)
    rw [he, he]
    simp only [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply, hinv]
  · intro X v
    rw [hP, hP, map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hD, he, he, hcov, hpL]
    have h := hcov k⁻¹ X (ρ k (p (ρ k⁻¹ v)))
    have hh (w : V) : ρ k⁻¹ (ρ k w) = w := by simpa only [inv_inv] using hinv k⁻¹ w
    rw [hh] at h
    rw [← h, hinv k]

/-- Restriction of an irreducible pair of compatible group and Lie algebra
actions to a finite-index subgroup is a finite direct sum of irreducible
pairs. The summands are the simple modules for the restricted joint action
algebra, whose submodules are exactly the subspaces invariant under both actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_finite_simple_decomposition_of_finiteIndex [Nontrivial V]
    (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (H : Subgroup K) [H.FiniteIndex] (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V,
      (∀ k v, v ∈ S → ρ k v ∈ S) → (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤) :
    let A := jointActionAlgebra (ρ.comp H.subtype) σ
    ∃ (n : ℕ) (S : Fin n → Submodule A V),
      (∀ i, IsSimpleModule A (S i)) ∧ Nonempty (V ≃ₗ[A] Π₀ i : Fin n, S i) := by
  let N := H.normalCore
  let A₀ := jointActionAlgebra (ρ.comp N.subtype) σ
  let A := jointActionAlgebra (ρ.comp H.subtype) σ
  have hle : A₀ ≤ A := Algebra.adjoin_mono fun b hb ↦ by
    rcases hb with ⟨k, rfl⟩ | h
    · exact Or.inl ⟨⟨k, H.normalCore_le k.property⟩, rfl⟩
    · exact Or.inr h
  obtain ⟨hsemi, hfin⟩ :=
    jointActionAlgebra_semisimple_and_finite_of_normal_finiteIndex ρ σ N adj hcov hirr
  let : IsSemisimpleModule A₀ V := hsemi
  let : Module.Finite A₀ V := hfin
  let : Module A₀ A := (Subalgebra.inclusion hle).toModule
  let : IsScalarTower A₀ A V := Subalgebra.inclusion.isScalarTower_right hle V
  let : Module.Finite A V := Module.Finite.of_restrictScalars_finite A₀ A V
  let J := N.subgroupOf H
  have hj : Function.Injective (QuotientGroup.map J N H.subtype le_rfl) := by
    intro x y h
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
    change (QuotientGroup.mk (u : K) : K ⧸ N) = QuotientGroup.mk (v : K) at h
    apply Quotient.sound
    have hrel : QuotientGroup.leftRel N (u : K) (v : K) := Quotient.exact h
    have hm : (u : K)⁻¹ * (v : K) ∈ N := (QuotientGroup.leftRel_apply).mp hrel
    exact (QuotientGroup.leftRel_apply).mpr hm
  let : Finite (H ⧸ J) := Finite.of_injective _ hj
  let : IsSemisimpleModule A V := (isSemisimpleModule_iff A V).mpr ⟨fun S ↦ by
    let W := S.restrictScalars ℂ
    have hsK (k : H) (v : V) (hv : v ∈ W) : ρ k v ∈ W :=
      S.smul_mem (⟨ρ k, Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)⟩ : A) hv
    have hsL (X : g) (v : V) (hv : v ∈ W) : σ X v ∈ W :=
      S.smul_mem (⟨σ X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩ : A) hv
    obtain ⟨S₀, hS₀⟩ := (exists_jointActionSubmodule_iff (ρ.comp N.subtype) σ W).mpr
      ⟨fun k v hv ↦ hsK ⟨k, H.normalCore_le k.property⟩ v hv, hsL⟩
    obtain ⟨T₀, hT₀⟩ := exists_isCompl S₀
    let p := (S₀.projection T₀ hT₀).restrictScalars ℂ
    have hp : LinearMap.IsProj W p := by
      rw [← hS₀]
      exact ⟨S₀.projection_apply_mem hT₀, fun v hv ↦ S₀.projection_apply_left hT₀ ⟨v, hv⟩⟩
    obtain ⟨P, hP, hPK, hPL⟩ := exists_invariant_projection_of_finiteIndex
      (ρ.comp H.subtype) σ J (fun k ↦ adj k) (fun k ↦ hcov k) W hsK p hp
      (fun k v ↦ (S₀.projection T₀ hT₀).map_smul
        (⟨ρ (k : H), Algebra.subset_adjoin (Or.inl ⟨⟨k, k.property⟩, rfl⟩)⟩ : A₀) v)
      (fun X v ↦ (S₀.projection T₀ hT₀).map_smul
        (⟨σ X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩ : A₀) v)
    obtain ⟨T, hT⟩ := (exists_jointActionSubmodule_iff (ρ.comp H.subtype) σ P.ker).mpr
      ⟨fun k v hv ↦ by simp only [LinearMap.mem_ker, hPK, LinearMap.mem_ker.mp hv, map_zero],
       fun X v hv ↦ by simp only [LinearMap.mem_ker, hPL, LinearMap.mem_ker.mp hv, map_zero]⟩
    refine ⟨T, ?_⟩
    have he : IsCompl (S.restrictScalars ℂ) (T.restrictScalars ℂ) := by
      rw [hT]
      exact hP.isCompl
    exact (Submodule.isCompl_restrictScalars_iff ℂ).mp he⟩
  obtain ⟨n, S, e, hs⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A V
  exact ⟨n, S, hs, ⟨e⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- If a normal subgroup of finite index fixes a line, restriction of an
irreducible joint action to that subgroup and the same Lie algebra is
irreducible.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isSimpleModule_jointAction_of_normal_finiteIndex_of_finrank_invariants_eq_one
    [Nontrivial V] (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (H : Subgroup K) [H.Normal] [H.FiniteIndex] (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V,
      (∀ k v, v ∈ S → ρ k v ∈ S) → (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hdim : Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) = 1) :
    IsSimpleModule (jointActionAlgebra (ρ.comp H.subtype) σ) V := by
  let A := jointActionAlgebra (ρ.comp H.subtype) σ
  let F := Representation.invariants (ρ.comp H.subtype)
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hdim]; decide)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hv₀ : (v : V) ≠ 0 := fun h ↦ hv (Subtype.ext h)
  have hline (w : V) (hw : w ∈ F) : ∃ c : ℂ, c • (v : V) = w := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hdim ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have hfix (k : K) : ρ k (v : V) ∈ F := by
    intro h
    let h' : H := ⟨k⁻¹ * h * k, by
      simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem (h : K) h.property k⁻¹⟩
    have he : ρ (h : K) (ρ k (v : V)) = ρ k (ρ (h' : K) (v : V)) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      congr 2
      change (h : K) * k = k * (k⁻¹ * (h : K) * k)
      rw [← mul_assoc, mul_inv_cancel_left]
    exact he.trans (congrArg (ρ k) (v.property h'))
  let W := Submodule.span A ({(v : V)} : Set V)
  have hvW : (v : V) ∈ W := Submodule.mem_span_singleton_self _
  have hW : W = ⊤ := by
    have hK (k : K) (w : V) (hw : w ∈ W.restrictScalars ℂ) :
        ρ k w ∈ W.restrictScalars ℂ := by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (show w ∈ W from hw)
      let a' : A := ⟨ρ k * a.val * ρ k⁻¹, conj_mem_jointActionAlgebra ρ σ H adj hcov k a⟩
      obtain ⟨c, hc⟩ := hline _ (hfix k)
      have hs : ρ k (a • (v : V)) = a' • ρ k (v : V) := by
        change ρ k (a.val (v : V)) = (ρ k * a.val * ρ k⁻¹) (ρ k (v : V))
        have hi : ρ k⁻¹ (ρ k (v : V)) = (v : V) := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        simp only [Module.End.mul_apply, hi]
      rw [hs, ← hc]
      exact W.smul_mem _ ((W.restrictScalars ℂ).smul_mem c hvW)
    have hL (X : g) (w : V) (hw : w ∈ W.restrictScalars ℂ) :
        σ X w ∈ W.restrictScalars ℂ :=
      W.smul_mem (⟨σ X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩ : A) hw
    rcases hirr (W.restrictScalars ℂ) hK hL with hb | ht
    · exact (hv₀ (by simpa only [hb, Submodule.mem_bot] using
        (show (v : V) ∈ W.restrictScalars ℂ from hvW))).elim
    · exact top_unique fun w _ ↦ show w ∈ W.restrictScalars ℂ from ht ▸ Submodule.mem_top
  have htop (P : Submodule A V) (hvP : (v : V) ∈ P) : P = ⊤ := by
    apply top_unique
    rw [← hW]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvP)
  let : IsSemisimpleModule A V :=
    (jointActionAlgebra_semisimple_and_finite_of_normal_finiteIndex ρ σ H adj hcov hirr).1
  apply (isSimpleModule_iff A V).mpr
  refine ⟨fun P ↦ ?_⟩
  obtain ⟨Q, hPQ⟩ := exists_isCompl P
  let p := P.projection Q hPQ
  have hpF : p (v : V) ∈ F := by
    intro h
    let a := jointActionCompactHom (ρ.comp H.subtype) σ h
    change a • p (v : V) = p (v : V)
    rw [← p.map_smul]
    exact congrArg p (v.property h)
  obtain ⟨c, hc⟩ := hline _ hpF
  by_cases hc₀ : c = 0
  · have hp₀ : p (v : V) = 0 := by rw [← hc, hc₀, zero_smul]
    have hQ := htop Q ((Submodule.projection_apply_eq_zero_iff hPQ).mp hp₀)
    left
    have hd := disjoint_iff.mp hPQ.disjoint
    simpa only [hQ, inf_top_eq] using hd
  · right
    apply htop
    have hpP : p (v : V) ∈ P.restrictScalars ℂ := P.projection_apply_mem hPQ _
    have hvP := (P.restrictScalars ℂ).smul_mem c⁻¹ hpP
    change (v : V) ∈ P.restrictScalars ℂ
    simpa only [← hc, smul_smul, inv_mul_cancel₀ hc₀, one_smul] using hvP

end Langlands.RealCoveringGroups
