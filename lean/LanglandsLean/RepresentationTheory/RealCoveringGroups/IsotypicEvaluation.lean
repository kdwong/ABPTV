import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Evaluation on multiplicity spaces
The evaluation map, isotypic dimension comparison, and tensor–multiplicity
unit used in ABPTV Lemma 10.2. These are supporting algebraic results;
the normalizer correspondence is established separately.
-/
noncomputable section
namespace Langlands.RealCoveringGroups
open scoped TensorProduct
variable {H F V : Type*} [Group H]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]

/-- Evaluation of an intertwiner on a vector, extended to the tensor product.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def multiplicityEvaluation (δ : Representation ℂ H F) (ρ : Representation ℂ H V) :
    δ.IntertwiningMap ρ ⊗[ℂ] F →ₗ[ℂ] V :=
  TensorProduct.lift
    { toFun := fun f => f.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem multiplicityEvaluation_tmul
    (δ : Representation ℂ H F) (ρ : Representation ℂ H V)
    (f : δ.IntertwiningMap ρ) (v : F) :
    multiplicityEvaluation δ ρ (f ⊗ₜ[ℂ] v) = f v := rfl

/-- Evaluation on one copy of an irreducible complex representation is bijective.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem multiplicityEvaluation_self_bijective
    (δ : Representation ℂ H F) [FiniteDimensional ℂ F]
    [Representation.IsIrreducible δ] :
    Function.Bijective (multiplicityEvaluation δ δ) := by
  let e : ℂ ≃ₗ[ℂ] δ.IntertwiningMap δ :=
    LinearEquiv.ofBijective (Algebra.linearMap ℂ (δ.IntertwiningMap δ))
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := δ))
  let t := TensorProduct.congr e (LinearEquiv.refl ℂ F)
  have heq : (multiplicityEvaluation δ δ).comp t.toLinearMap =
      (TensorProduct.lid ℂ F).toLinearMap := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro c
    apply LinearMap.ext
    intro v
    change (algebraMap ℂ (δ.IntertwiningMap δ) c) v = c • v
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hb : Function.Bijective ((multiplicityEvaluation δ δ).comp t.toLinearMap) := by
    rw [heq]
    exact (TensorProduct.lid ℂ F).bijective
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := t.surjective x
    obtain ⟨b, rfl⟩ := t.surjective y
    exact congrArg t (hb.injective h)
  · intro v
    obtain ⟨x, hx⟩ := hb.surjective v
    exact ⟨t x, hx⟩

open scoped MonoidAlgebra

/-- The dimension of the tensor multiplicity space of an isotypic representation.
This is the dimension comparison needed to turn surjective evaluation into an isomorphism.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem finrank_multiplicity_tensor_of_isotypic
    (δ : Representation ℂ H F) (ρ : Representation ℂ H V)
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ V]
    [Representation.IsIrreducible δ]
    [IsSemisimpleModule ℂ[H] ρ.asModule]
    (h : IsIsotypicOfType ℂ[H] ρ.asModule δ.asModule) :
    Module.finrank ℂ (δ.IntertwiningMap ρ ⊗[ℂ] F) = Module.finrank ℂ V := by
  classical
  have : Module.Finite ℂ[H] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ ℂ[H] ρ.asModule
  obtain ⟨n, ⟨e⟩⟩ := h.linearEquiv_fun
  let q : (δ.asModule →ₗ[ℂ[H]] ρ.asModule) ≃ₗ[ℂ]
      (Fin n → Module.End ℂ[H] δ.asModule) :=
    { toFun := fun f i => (LinearMap.proj i).comp (e.toLinearMap.comp f)
      invFun := fun fs => e.symm.toLinearMap.comp (LinearMap.pi fs)
      left_inv := fun f => by ext x; simp
      right_inv := fun fs => by ext i x; simp
      map_add' := fun f g => by ext i x; simp
      map_smul' := fun c f => by
        ext i x
        change e (c • f x) i = c • e (f x) i
        exact congrFun ((e.restrictScalars ℂ).map_smul c (f x)) i }
  have : Module.Finite ℂ (Module.End ℂ[H] δ.asModule) :=
    Module.Finite.equiv (Representation.IntertwiningMap.equivLinearMapAsModule δ δ)
  have hend : Module.finrank ℂ (Module.End ℂ[H] δ.asModule) = 1 := by
    rw [← (Representation.IntertwiningMap.equivLinearMapAsModule δ δ).finrank_eq]
    exact Representation.IsIrreducible.finrank_intertwiningMap_self δ
  have hhom : Module.finrank ℂ (δ.IntertwiningMap ρ) = n := by
    rw [(Representation.IntertwiningMap.equivLinearMapAsModule δ ρ).finrank_eq,
      q.finrank_eq, Module.finrank_pi_fintype]
    simp [hend]
  have hv : Module.finrank ℂ V = n * Module.finrank ℂ F := by
    rw [← ρ.asModuleEquiv.finrank_eq, (e.restrictScalars ℂ).finrank_eq,
      Module.finrank_pi_fintype]
    simp [δ.asModuleEquiv.finrank_eq]
  rw [Module.finrank_tensorProduct, hhom, hv]

/-- Surjective evaluation fills the isotypic component of the
fixed irreducible type.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem isotypicComponent_eq_top_of_multiplicityEvaluation_surjective
    (δ : Representation ℂ H F) (ρ : Representation ℂ H V)
    [Representation.IsIrreducible δ]
    (hs : Function.Surjective (multiplicityEvaluation δ ρ)) :
    isotypicComponent ℂ[H] ρ.asModule δ.asModule = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨x, hx⟩ := hs (ρ.asModuleEquiv v)
  have hm : ρ.asModuleEquiv.symm (multiplicityEvaluation δ ρ x) ∈
      isotypicComponent ℂ[H] ρ.asModule δ.asModule := by
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f w =>
      let fm := Representation.IntertwiningMap.equivLinearMapAsModule δ ρ f
      have hf := LinearMap.le_comap_isotypicComponent δ.asModule fm
      have ht : isotypicComponent ℂ[H] δ.asModule δ.asModule = ⊤ :=
        isotypicComponent_eq_top_iff.mpr (IsIsotypicOfType.of_isSimpleModule ℂ[H] δ.asModule)
      have hmem : δ.asModuleEquiv.symm w ∈
          isotypicComponent ℂ[H] δ.asModule δ.asModule := by rw [ht]; trivial
      exact hf hmem
    | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  simpa only [hx, LinearEquiv.symm_apply_apply] using hm

/-- Surjective evaluation forces the target to be isotypic of the fixed irreducible type.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem isotypic_of_multiplicityEvaluation_surjective
    (δ : Representation ℂ H F) (ρ : Representation ℂ H V)
    [Representation.IsIrreducible δ]
    (hs : Function.Surjective (multiplicityEvaluation δ ρ)) :
    IsIsotypicOfType ℂ[H] ρ.asModule δ.asModule :=
  IsIsotypicOfType.of_isotypicComponent_eq_top
    (isotypicComponent_eq_top_of_multiplicityEvaluation_surjective δ ρ hs)

/-- Surjective evaluation from a simple type implies semisimplicity
of the target as a module for the group algebra.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem isSemisimpleModule_of_multiplicityEvaluation_surjective
    (δ : Representation ℂ H F) (ρ : Representation ℂ H V)
    [Representation.IsIrreducible δ]
    (hs : Function.Surjective (multiplicityEvaluation δ ρ)) :
    IsSemisimpleModule ℂ[H] ρ.asModule := by
  let : IsSimpleModule ℂ[H] δ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule δ).mp inferInstance
  have h := isotypicComponent_eq_top_of_multiplicityEvaluation_surjective δ ρ hs
  have hS : IsSemisimpleModule ℂ[H] (isotypicComponent ℂ[H] ρ.asModule δ.asModule) :=
    inferInstance
  rw [h] at hS
  exact (Submodule.topEquiv : (⊤ : Submodule ℂ[H] ρ.asModule) ≃ₗ[ℂ[H]] ρ.asModule)
    |>.isSemisimpleModule_iff.mp hS

section Unit
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The tensor–multiplicity unit sends a vector to tensoring with that vector.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def multiplicityTensorUnit (δ : Representation ℂ H F) :
    E →ₗ[ℂ] δ.IntertwiningMap ((Representation.trivial ℂ H E).tprod δ) where
  toFun e :=
    { toLinearMap := TensorProduct.mk ℂ E F e
      isIntertwining' h := by
        ext f
        simp [Representation.tprod_apply] }
  map_add' e e' := by ext f; simp
  map_smul' c e := by ext f; simp

@[simp] theorem multiplicityTensorUnit_apply (δ : Representation ℂ H F) (e : E) (f : F) :
    multiplicityTensorUnit δ e f = e ⊗ₜ[ℂ] f := rfl

/-- The tensor unit is injective when the fixed representation is nonzero.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem multiplicityTensorUnit_injective (δ : Representation ℂ H F) [Nontrivial F] :
    Function.Injective (multiplicityTensorUnit (E := E) δ) := by
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hf
  intro e e' h
  have ht := DFunLike.congr_fun h f
  have he := congrArg (fun x : E ⊗[ℂ] F =>
    TensorProduct.rid ℂ E (TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) l x)) ht
  simpa [hl] using he

/-- The evaluation onto a tensor product is surjective, since pure tensors are evaluations.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem multiplicityEvaluation_tensor_surjective (δ : Representation ℂ H F) :
    Function.Surjective (multiplicityEvaluation δ ((Representation.trivial ℂ H E).tprod δ)) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul e f => exact ⟨multiplicityTensorUnit δ e ⊗ₜ[ℂ] f, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩

/-- For a finite group, tensoring with a fixed irreducible type and taking its
multiplicity space recovers the original vector space.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem multiplicityTensorUnit_bijective [Finite H]
    (δ : Representation ℂ H F) [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ E] [Representation.IsIrreducible δ] :
    Function.Bijective (multiplicityTensorUnit (E := E) δ) := by
  have : Nontrivial δ.asModule := IsSimpleModule.nontrivial ℂ[H] δ.asModule
  have : Nontrivial F := δ.asModuleEquiv.symm.toEquiv.nontrivial
  let τ := (Representation.trivial ℂ H E).tprod δ
  have hi := isotypic_of_multiplicityEvaluation_surjective δ τ
    (multiplicityEvaluation_tensor_surjective (E := E) δ)
  have hd := finrank_multiplicity_tensor_of_isotypic δ τ hi
  have hh : Module.finrank ℂ (δ.IntertwiningMap τ) = Module.finrank ℂ E := by
    apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℂ) (M := F))
    simpa only [Module.finrank_tensorProduct] using hd
  have hinj := multiplicityTensorUnit_injective (E := E) δ
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hh.symm).mp hinj⟩

end Unit
end Langlands.RealCoveringGroups

