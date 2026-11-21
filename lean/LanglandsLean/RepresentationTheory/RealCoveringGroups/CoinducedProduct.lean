import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedTransitivity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Equivariant functions on a product group -/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {G H B C V W : Type*} [Group G] [Group H] [Group B] [Group C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : B →* G) (j : C →* H) (σ : Representation ℂ B V) (τ : Representation ℂ C W)

local notation "D" => Representation.tprod (σ.comp (MonoidHom.fst B C))
  (τ.comp (MonoidHom.snd B C))
local notation "P" => Representation.tprod (MonoidHom.comp (coind i σ) (MonoidHom.fst G H))
  (MonoidHom.comp (coind j τ) (MonoidHom.snd G H))

set_option backward.isDefEq.respectTransparency false in
private def coinducedProductBilinear : coindV i σ →ₗ[ℂ] coindV j τ →ₗ[ℂ] coindV (i.prodMap j) D :=
  LinearMap.mk₂ ℂ (fun f h ↦ ⟨fun x ↦ f.val x.1 ⊗ₜ[ℂ] h.val x.2, by
    intro b x
    change f.val (i b.1 * x.1) ⊗ₜ[ℂ] h.val (j b.2 * x.2) =
      σ b.1 (f.val x.1) ⊗ₜ[ℂ] τ b.2 (h.val x.2)
    rw [f.property b.1 x.1, h.property b.2 x.2]⟩)
    (fun f h k ↦ Subtype.ext (funext fun x ↦ by
      exact TensorProduct.add_tmul _ _ _))
    (fun c f h ↦ Subtype.ext (funext fun x ↦ by
      exact (TensorProduct.smul_tmul' _ _ _).symm))
    (fun f h k ↦ Subtype.ext (funext fun x ↦ by
      exact TensorProduct.tmul_add _ _ _))
    (fun c f h ↦ Subtype.ext (funext fun x ↦ by
      exact TensorProduct.tmul_smul _ _ _))

/-- The tensor product of equivariant functions maps to the equivariant
functions of the product, compatibly with right translation.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
def coinducedProductIntertwiner : Representation.IntertwiningMap P (coind (i.prodMap j) D) :=
  ⟨TensorProduct.lift (coinducedProductBilinear i j σ τ), fun g ↦ by
    apply TensorProduct.ext'
    intro f h
    change TensorProduct.lift (coinducedProductBilinear i j σ τ)
        ((coind i σ) g.1 f ⊗ₜ[ℂ] (coind j τ) g.2 h) =
      (coind (i.prodMap j) D) g (TensorProduct.lift (coinducedProductBilinear i j σ τ)
        (f ⊗ₜ[ℂ] h))
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    rfl⟩

theorem coinducedProductIntertwiner_tmul (f : coindV i σ) (h : coindV j τ) (x : G × H) :
    (coinducedProductIntertwiner i j σ τ (f ⊗ₜ[ℂ] h)).val x = f.val x.1 ⊗ₜ[ℂ] h.val x.2 := by
  change (TensorProduct.lift (coinducedProductBilinear i j σ τ) (f ⊗ₜ[ℂ] h)).val x = _
  rw [TensorProduct.lift.tmul]
  rfl

/-- A separating family on one factor of a tensor product is still
separating after tensoring each map with the identity.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem tensor_map_left_eq_zero_of_evaluations {ι U U' E : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    [AddCommGroup E] [Module ℂ E] (ev : ι → U →ₗ[ℂ] U')
    (hsep : ∀ u, (∀ k, ev k u = 0) → u = 0)
    (x : U ⊗[ℂ] E) (hz : ∀ k, TensorProduct.map (ev k) (.id : E →ₗ[ℂ] E) x = 0) :
    x = 0 := by
  classical
  let b := Module.Free.chooseBasis ℂ E
  let e := TensorProduct.equivFinsuppOfBasisRight (M := U) b
  let e' := TensorProduct.equivFinsuppOfBasisRight (M := U') b
  apply e.injective
  ext l
  change e x l = 0
  apply hsep
  intro k
  have he (y : U ⊗[ℂ] E) : e' (TensorProduct.map (ev k) (.id : E →ₗ[ℂ] E) y) l =
      ev k (e y l) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
    | tmul u v =>
      simp only [e, e', TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  rw [← he, hz, map_zero, Finsupp.zero_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise evaluation on the product separates the tensors of
equivariant functions.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem coinducedProductIntertwiner_injective :
    Function.Injective (coinducedProductIntertwiner i j σ τ) := by
  let F := (coinducedProductIntertwiner i j σ τ).toLinearMap
  change Function.Injective F
  intro x y hxy
  apply sub_eq_zero.mp
  let z := x - y
  change z = 0
  have hz' : F z = 0 := by rw [show z = x - y from rfl, map_sub, hxy, sub_self]
  let ev (g : G) : coindV i σ →ₗ[ℂ] V := (LinearMap.proj g).comp (coindV i σ).subtype
  let ev' (h : H) : coindV j τ →ₗ[ℂ] W := (LinearMap.proj h).comp (coindV j τ).subtype
  have hsep : ∀ f, (∀ g, ev g f = 0) → f = 0 := fun f hf ↦ Subtype.ext (funext hf)
  have hsep' : ∀ f, (∀ h, ev' h f = 0) → f = 0 := fun f hf ↦ Subtype.ext (funext hf)
  have he (g : G) (h : H) (y : coindV i σ ⊗[ℂ] coindV j τ) :
      TensorProduct.map (ev g) (ev' h) y = (F y).val (g, h) := by
    induction y using TensorProduct.induction_on with
    | zero => simp [F]
    | add y z hy hz => simp only [map_add, hy, hz, Submodule.coe_add, Pi.add_apply]
    | tmul u v =>
      rw [TensorProduct.map_tmul]
      exact (coinducedProductIntertwiner_tmul i j σ τ u v (g, h)).symm
  let c := TensorProduct.comm ℂ (coindV i σ) (coindV j τ)
  apply c.injective
  rw [map_zero]
  apply tensor_map_left_eq_zero_of_evaluations ev' hsep'
  intro h
  change TensorProduct.map (ev' h) LinearMap.id
    (TensorProduct.comm ℂ (coindV i σ) (coindV j τ) z) = 0
  rw [TensorProduct.map_comm]
  apply (TensorProduct.comm ℂ (coindV i σ) W).map_eq_zero_iff.mpr
  apply tensor_map_left_eq_zero_of_evaluations ev hsep
  intro g
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
    he, hz']
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The product of two compact-finite equivariant functions is compact-finite
for the product compact action.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem coinducedProductIntertwiner_mem_kFiniteVectors
    {K L : Type*} [Monoid K] [Monoid L] (k : K →* G) (l : L →* H)
    {f : coindV i σ} {h : coindV j τ}
    (hf : f ∈ kFiniteVectors ((coind i σ).comp k))
    (hh : h ∈ kFiniteVectors ((coind j τ).comp l)) :
    coinducedProductIntertwiner i j σ τ (f ⊗ₜ[ℂ] h) ∈
      kFiniteVectors ((coind (i.prodMap j) D).comp (k.prodMap l)) := by
  obtain ⟨S, hfS, hS⟩ := hf
  obtain ⟨T, hhT, hT⟩ := hh
  let := hS
  let := hT
  let s : Representation.IntertwiningMap
      (S.toRepresentation.comp (MonoidHom.fst K L))
      ((coind i σ).comp (k.comp (MonoidHom.fst K L))) :=
    ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  let t : Representation.IntertwiningMap
      (T.toRepresentation.comp (MonoidHom.snd K L))
      ((coind j τ).comp (l.comp (MonoidHom.snd K L))) :=
    ⟨T.toSubmodule.subtype, fun _ ↦ rfl⟩
  let F : Representation.IntertwiningMap
      (Representation.tprod ((coind i σ).comp (k.comp (MonoidHom.fst K L)))
        ((coind j τ).comp (l.comp (MonoidHom.snd K L))))
      ((coind (i.prodMap j) D).comp (k.prodMap l)) :=
    ⟨(coinducedProductIntertwiner i j σ τ).toLinearMap, fun u ↦
      (coinducedProductIntertwiner i j σ τ).isIntertwining' ((k.prodMap l) u)⟩
  let J := F.comp (s.tensor t)
  exact ⟨J.range, ⟨(⟨f, hfS⟩ : S.toSubmodule) ⊗ₜ[ℂ] (⟨h, hhT⟩ : T.toSubmodule), by
    change F (TensorProduct.map S.toSubmodule.subtype T.toSubmodule.subtype
      ((⟨f, hfS⟩ : S.toSubmodule) ⊗ₜ[ℂ] (⟨h, hhT⟩ : T.toSubmodule))) = _
    rw [TensorProduct.map_tmul]
    rfl⟩, Module.Finite.range J.toLinearMap⟩

end Langlands.RealCoveringGroups
