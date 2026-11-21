import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Complex.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import Mathlib.RepresentationTheory.Intertwining

/-!
# Complexified complements and their symbols

Scalar extension preserves complementary subspaces. In the Cartan
decomposition this identifies the complement used in relative PBW.
Equivariant equivalences transport the scalar-symbol property.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Extension of scalars preserves complementary subspaces.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem isCompl_baseChangeSubmodules
    {F S V : Type*} [Field F] [CommSemiring S] [Algebra F S]
    [AddCommGroup V] [Module F V]
    {p q : Submodule F V} (h : IsCompl p q) : IsCompl (p.baseChange S) (q.baseChange S) := by
  let π := p.projectionOnto q h
  have hp : π.comp p.subtype = LinearMap.id := p.projectionOnto_comp_subtype h
  have hq : π.comp q.subtype = 0 := by
    apply LinearMap.ext
    exact fun x ↦ p.projectionOnto_apply_right h x
  have hpS : (π.baseChange S).comp (p.subtype.baseChange S) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id]
  have hqS : (π.baseChange S).comp (q.subtype.baseChange S) = 0 := by
    rw [← LinearMap.baseChange_comp, hq, LinearMap.baseChange_zero]
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨u, rfl⟩ ⟨v, hv⟩
    have he := congrArg (π.baseChange S) hv
    change ((π.baseChange S).comp (q.subtype.baseChange S)) v =
      ((π.baseChange S).comp (p.subtype.baseChange S)) u at he
    rw [hpS, hqS, LinearMap.zero_apply, LinearMap.id_apply] at he
    rw [← he, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x hx
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul a x =>
      have hx : x ∈ p ⊔ q := (codisjoint_iff.mp h.codisjoint).symm ▸ Submodule.mem_top
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      rw [← huv, TensorProduct.tmul_add]
      exact (p.baseChange S ⊔ q.baseChange S).add_mem
        (Submodule.mem_sup_left (Submodule.tmul_mem_baseChange_of_mem a hu))
        (Submodule.mem_sup_right (Submodule.tmul_mem_baseChange_of_mem a hv))
    | add x y hx hy => exact (p.baseChange S ⊔ q.baseChange S).add_mem hx hy

/-- The scalar extension of a subspace is linearly equivalent to its image
in the scalar extension of the ambient space.

Blueprint: unitary_shimura.distinguished_factor
-/
def submoduleBaseChangeEquiv
    {F S V : Type*} [Field F] [CommSemiring S] [Algebra F S]
    [AddCommGroup V] [Module F V] (p : Submodule F V) :
    S ⊗[F] p ≃ₗ[S] p.baseChange S :=
  LinearEquiv.ofBijective (p.toBaseChange S) ⟨by
    obtain ⟨q, h⟩ := p.exists_isCompl
    let π := p.projectionOnto q h
    have hp : π.comp p.subtype = LinearMap.id := p.projectionOnto_comp_subtype h
    have hpS : (π.baseChange S).comp (p.subtype.baseChange S) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id]
    intro x y he
    have he' := congrArg (fun z : p.baseChange S ↦ π.baseChange S (z : S ⊗[F] V)) he
    change ((π.baseChange S).comp (p.subtype.baseChange S)) x =
      ((π.baseChange S).comp (p.subtype.baseChange S)) y at he'
    simpa only [hpS, LinearMap.id_apply] using he', p.toBaseChange_surjective S⟩

@[simp] theorem submoduleBaseChangeEquiv_tmul
    {F S V : Type*} [Field F] [CommSemiring S] [Algebra F S]
    [AddCommGroup V] [Module F V] (p : Submodule F V) (z : S) (x : p) :
    (submoduleBaseChangeEquiv (S := S) p (z ⊗ₜ[F] x) : S ⊗[F] V) = z ⊗ₜ[F] (x : V) :=
  rfl

/-- The complexified negative eigenspace complements the complexified fixed Lie subalgebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem isCompl_complexified_cartan_eigenspaces
    {g : Type*} [LieRing g] [LieAlgebra ℝ g]
    (ϑ : g ≃ₗ⁅ℝ⁆ g) (hϑ : Function.Involutive ϑ) :
    IsCompl ((Module.End.eigenspace ϑ.toLinearMap (-1)).baseChange ℂ)
      (complexifiedLieSubalgebra (fixedLieSubalgebra ϑ)).toSubmodule := by
  have hfix : (fixedLieSubalgebra ϑ).toSubmodule = Module.End.eigenspace ϑ.toLinearMap 1 := by
    ext x
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact mem_fixedLieSubalgebra ϑ x
  change IsCompl ((Module.End.eigenspace ϑ.toLinearMap (-1)).baseChange ℂ)
    ((fixedLieSubalgebra ϑ).toSubmodule.baseChange ℂ)
  rw [hfix]
  exact isCompl_baseChangeSubmodules (involution_eigenspaces_isCompl ϑ hϑ).symm

/-- A linear equivalence induces a linear equivalence on homogeneous symmetric powers.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_symmetricPower_linearEquiv
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (n : ℕ) :
    ∃ A : Sym[ℂ]^n V ≃ₗ[ℂ] Sym[ℂ]^n W,
      (∀ x : Fin n → V, A (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (e ∘ x)) ∧
      ∀ y : Fin n → W, A.symm (SymmetricPower.tprod ℂ y) = SymmetricPower.tprod ℂ (e.symm ∘ y) := by
  obtain ⟨A, hA, _⟩ := existsUnique_symmetricPower_map e.toLinearMap n
  obtain ⟨B, hB, _⟩ := existsUnique_symmetricPower_map e.symm.toLinearMap n
  have hBA : B.comp A = LinearMap.id := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
    intro x
    rw [LinearMap.comp_apply, hA, hB, LinearMap.id_apply]
    congr 1
    funext i
    exact e.symm_apply_apply (x i)
  have hAB : A.comp B = LinearMap.id := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) W)
    intro y
    rw [LinearMap.comp_apply, hB, hA, LinearMap.id_apply]
    congr 1
    funext i
    exact e.apply_symm_apply (y i)
  exact ⟨LinearEquiv.ofLinearMap A B hAB hBA, hA, hB⟩

/-- An equivariant linear equivalence transports invariant scalar symbols.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_invariant_tensor_of_equivariant_linearEquiv
    {K S T V : Type*} [Group K]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup V] [Module ℂ V]
    (R : Representation ℂ K S) (R' : Representation ℂ K T)
    (μ : Representation ℂ K V) (e : S ≃ₗ[ℂ] T)
    (he : ∀ k x, e (R k x) = R' k (e x))
    (h : ∀ a : μ.IntertwiningMap (R.tprod μ),
      ∃ s : S, (∀ k, R k s = s) ∧ ∀ v, a v = s ⊗ₜ[ℂ] v)
    (f : μ.IntertwiningMap (R'.tprod μ)) :
    ∃ t : T, (∀ k, R' k t = t) ∧ ∀ v, f v = t ⊗ₜ[ℂ] v := by
  let j : R.IntertwiningMap R' :=
    ⟨e.toLinearMap, fun k ↦ LinearMap.ext (he k)⟩
  let i : R'.IntertwiningMap R :=
    ⟨e.symm.toLinearMap, fun k ↦ LinearMap.ext fun x ↦ by
      change e.symm (R' k x) = R k (e.symm x)
      apply e.injective
      rw [e.apply_symm_apply, he, e.apply_symm_apply]⟩
  obtain ⟨s, hs, ha⟩ := h ((i.rTensor μ).comp f)
  have hji : (j.rTensor μ).toLinearMap.comp (i.rTensor μ).toLinearMap = LinearMap.id := by
    apply TensorProduct.ext'
    intro x v
    change e (e.symm x) ⊗ₜ[ℂ] v = x ⊗ₜ[ℂ] v
    rw [e.apply_symm_apply]
  refine ⟨e s, fun k ↦ (he k s).symm.trans (congrArg e (hs k)), fun v ↦ ?_⟩
  have hh := congrArg (j.rTensor μ) (ha v)
  change ((j.rTensor μ).toLinearMap.comp (i.rTensor μ).toLinearMap) (f v) =
    e s ⊗ₜ[ℂ] v at hh
  simpa only [hji, LinearMap.id_apply] using hh

end Langlands.RealCoveringGroups
