import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductUnitarity
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraActionRestriction

/-!
# Irreducibility of external tensor products

A compact type of multiplicity one forces the endomorphism algebra of
a simple module to consist of scalars. The Jacobson density theorem
then gives irreducibility for the external tensor product.

The home entry is `unitary_shimura.tensor_product_irreducibility`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {A B V W : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [AddCommGroup W] [Module ℂ W] [Module B W] [IsScalarTower ℂ B W]

/-- Every endomorphism of a simple module is scalar if a nonzero compact
intertwining space has dimension one.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem endomorphism_isScalar_of_multiplicity_one
    {K U : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    [IsSimpleModule A V] (μ : Representation ℂ K U) (k : K →* A)
    (i : μ.IntertwiningMap (algebraActionRepresentation k V)) (hi : i ≠ 0)
    (hm : Module.finrank ℂ (μ.IntertwiningMap (algebraActionRepresentation k V)) = 1)
    (f : Module.End A V) : ∃ c : ℂ, ∀ v, f v = c • v := by
  let j := (algebraActionIntertwiner k f).comp i
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp hm j
  have he (u : U) : f (i u) = c • i u :=
    (DFunLike.congr_fun hc u).symm
  let g : Module.End A V := f - c • LinearMap.id
  obtain ⟨u, hu⟩ : ∃ u, i u ≠ 0 := by
    by_contra! hh
    exact hi (DFunLike.ext _ _ hh)
  have hg : g = 0 := by
    rcases LinearMap.injective_or_eq_zero g with h | h
    · exfalso
      apply hu
      apply h
      rw [map_zero]
      change f (i u) - c • i u = 0
      exact sub_eq_zero.mpr (he u)
    · exact h
  refine ⟨c, fun v ↦ sub_eq_zero.mp ?_⟩
  change g v = 0
  rw [hg]
  rfl

private theorem exists_smul_eq_of_simpleModule {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [IsSimpleModule R E] {v : E} (hv : v ≠ 0) (w : E) :
    ∃ a : R, a • v = w := by
  have hw : w ∈ Submodule.span R {v} := by
    rw [IsSimpleModule.span_singleton_eq_top R hv]
    exact Submodule.mem_top
  exact Submodule.mem_span_singleton.mp hw

/-- Any complex subspace of the tensor product invariant under both factor
algebras is trivial or the whole space, provided the factors are simple
and the first has scalar endomorphisms.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem eq_bot_or_eq_top_of_tensor_invariant
    [IsSimpleModule A V] [IsSimpleModule B W]
    (hEnd : ∀ f : Module.End A V, ∃ c : ℂ, ∀ v, f v = c • v)
    (S : Submodule ℂ (V ⊗[ℂ] W))
    (hV : ∀ (a : A) x, x ∈ S → ((Algebra.lsmul ℂ ℂ V a).rTensor W) x ∈ S)
    (hW : ∀ (b : B) x, x ∈ S → ((Algebra.lsmul ℂ ℂ W b).lTensor V) x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  classical
  by_cases hS : S = ⊥
  · exact Or.inl hS
  right
  obtain ⟨x, hx, hx₀⟩ := S.ne_bot_iff.mp hS
  let e := Module.Free.chooseBasis ℂ V
  obtain ⟨q, hq⟩ := TensorProduct.eq_repr_basis_left e x
  have hq₀ : q ≠ 0 := by
    intro he
    apply hx₀
    rw [← hq, he]
    simp
  obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
    by_contra! h
    exact hq₀ (Finsupp.ext h)
  let F : V →ₗ[ℂ] V := (e.coord j).smulRight (e j)
  let G : Module.End (Module.End A V) V :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := by
        intro f v
        obtain ⟨c, hc⟩ := hEnd f
        change F (f v) = f (F v)
        simp only [hc, map_smul] }
  obtain ⟨a, ha⟩ := jacobson_density G (q.support.image e)
  have hacts (i : _) (hi : i ∈ q.support) :
      (Algebra.lsmul ℂ ℂ V a) (e i) = if i = j then e j else 0 := by
    have hh := ha (e i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    change F (e i) = a • e i at hh
    change a • e i = _
    rw [← hh]
    by_cases hij : i = j
    · subst i
      simp [F]
    · simp [F, hij, Ne.symm hij]
  have h₀ : e j ⊗ₜ[ℂ] q j ∈ S := by
    have hax := hV a x hx
    rw [← hq] at hax
    change ((Algebra.lsmul ℂ ℂ V a).rTensor W)
      (∑ i ∈ q.support, e i ⊗ₜ[ℂ] q i) ∈ S at hax
    rw [map_sum, Finset.sum_eq_single j] at hax
    · simpa [LinearMap.rTensor_tmul, hacts j (Finsupp.mem_support_iff.mpr hj)] using hax
    · intro i hi hij
      simp [hacts i hi, hij]
    · intro hj'
      exact (hj' (Finsupp.mem_support_iff.mpr hj)).elim
  apply top_unique
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | tmul v w =>
    obtain ⟨a', ha'⟩ := exists_smul_eq_of_simpleModule (R := A) (e.ne_zero j) v
    obtain ⟨b', hb'⟩ := exists_smul_eq_of_simpleModule (R := B) hj w
    have ht := hW b' _ (hV a' _ h₀)
    simpa [ha', hb'] using ht

section JointActions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H L M U : Type*} [Group K] [Group H]
  [LieRing L] [LieRing M] [LieAlgebra ℂ L] [LieAlgebra ℂ M]
  [AddCommGroup U] [Module ℂ U]

private theorem preserves_submodule_of_adjoin {T : Type*} [AddCommGroup T] [Module ℂ T]
    (S : Submodule ℂ T) (f : Module.End ℂ V →ₐ[ℂ] Module.End ℂ T)
    {s : Set (Module.End ℂ V)} (hs : ∀ a ∈ s, ∀ x ∈ S, f a x ∈ S)
    {a : Module.End ℂ V} (ha : a ∈ Algebra.adjoin ℂ s) : ∀ x ∈ S, f a x ∈ S := by
  refine Algebra.adjoin_induction (p := fun b _ ↦ ∀ x ∈ S, f b x ∈ S) hs ?_ ?_ ?_ ha
  · intro c x hx
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem c hx
  · intro a b _ _ ha hb x hx
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (ha x hx) (hb x hx)
  · intro a b _ _ ha hb x hx
    rw [map_mul, Module.End.mul_apply]
    exact ha _ (hb x hx)

/-- An invariant complex subspace of the external tensor product of
simple joint action modules is zero or the whole product if the first
factor contains a compact type of multiplicity one.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem eq_bot_or_eq_top_of_externalTensorProduct
    (ρ : Representation ℂ K V) (π : Representation ℂ H W)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : M →ₗ⁅ℂ⁆ Module.End ℂ W)
    [IsSimpleModule (jointActionAlgebra ρ σ) V] [IsSimpleModule (jointActionAlgebra π τ) W]
    (μ : Representation ℂ K U) (i : μ.IntertwiningMap ρ) (hi : i ≠ 0)
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (S : Submodule ℂ (V ⊗[ℂ] W))
    (hK : ∀ (k : K × H) x, x ∈ S →
      Representation.tprod (ρ.comp (MonoidHom.fst K H)) (π.comp (MonoidHom.snd K H)) k x ∈ S)
    (hL : ∀ (X : L × M) x, x ∈ S → tensorProductLieAction σ τ X x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  have hEnd (f : Module.End (jointActionAlgebra ρ σ) V) : ∃ c : ℂ, ∀ v, f v = c • v := by
    have hk := algebraActionRepresentation_jointActionCompactHom ρ σ
    let j : μ.IntertwiningMap (algebraActionRepresentation (jointActionCompactHom ρ σ) V) :=
      ⟨i.toLinearMap, fun k ↦ by rw [hk]; exact i.isIntertwining' k⟩
    have hj : j ≠ 0 := fun h ↦ hi (DFunLike.ext _ _ fun u ↦ DFunLike.congr_fun h u)
    have hjm : Module.finrank ℂ
        (μ.IntertwiningMap (algebraActionRepresentation (jointActionCompactHom ρ σ) V)) = 1 := by
      rw [hk]
      exact hm
    exact endomorphism_isScalar_of_multiplicity_one μ (jointActionCompactHom ρ σ) j hj hjm f
  refine eq_bot_or_eq_top_of_tensor_invariant
    (A := jointActionAlgebra ρ σ) (B := jointActionAlgebra π τ) hEnd S ?_ ?_
  · rintro ⟨a, ha⟩ x hx
    change (Module.End.rTensorAlgHom ℂ V W a) x ∈ S
    apply preserves_submodule_of_adjoin S (Module.End.rTensorAlgHom ℂ V W) ?_ ha x hx
    rintro _ (⟨k, rfl⟩ | ⟨X, rfl⟩) y hy
    · change (ρ k).rTensor W y ∈ S
      simpa [LinearMap.rTensor, MonoidHom.comp_apply, Module.End.one_eq_id] using hK (k, 1) y hy
    · change (σ X).rTensor W y ∈ S
      simpa [tensorProductLieAction] using hL (X, 0) y hy
  · rintro ⟨a, ha⟩ x hx
    change (Module.End.lTensorAlgHom ℂ W V a) x ∈ S
    apply preserves_submodule_of_adjoin S (Module.End.lTensorAlgHom ℂ W V) ?_ ha x hx
    rintro _ (⟨k, rfl⟩ | ⟨X, rfl⟩) y hy
    · change (π k).lTensor V y ∈ S
      simpa [LinearMap.lTensor, MonoidHom.comp_apply, Module.End.one_eq_id] using hK (1, k) y hy
    · change (τ X).lTensor V y ∈ S
      simpa [tensorProductLieAction] using hL (0, X) y hy

end JointActions

end Langlands.RealCoveringGroups
