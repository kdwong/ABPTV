import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupDecomposition
import Mathlib.RepresentationTheory.FDRep
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalPiTensorDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCartanConstituents
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! # Irreducible constituents on finite products of Cartan factors -/

noncomputable section

open Representation
open scoped TensorProduct PiTensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

private def cartanProductFactorFirst {ι : Type*} [DecidableEq ι]
    (G : ι → Type*) [∀ j, Group (G j)] (i : ι) :
    (∀ j, G j) ≃* (G i × (∀ j : ({i}ᶜ : Set ι), G j)) :=
  (splitFactorProductGroupEquiv G i).trans MulEquiv.prodComm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private def reassemblePiCartanTensor {ι : Type*} [DecidableEq ι]
    {G : ι → Type*} [∀ j, Group (G j)] (i : ι)
    (δ₀ : ∀ j : ({i}ᶜ : Set ι), FDRep ℂ (G j))
    (δᵢ : FDRep ℂ (G i)) (η : FDRep ℂ (∀ j : ({i}ᶜ : Set ι), G j))
    (a : Representation.Equiv (externalPiTensorProduct (fun j ↦ (δ₀ j).ρ)) η.ρ) :
    let δ : ∀ j, FDRep ℂ (G j) := Function.subtypeNeLift i δ₀ δᵢ
    let P := ∀ j : ({i}ᶜ : Set ι), G j
    let τ := Representation.tprod (δᵢ.ρ.comp (MonoidHom.fst (G i) P))
      (η.ρ.comp (MonoidHom.snd (G i) P))
    Representation.Equiv (externalPiTensorProduct (fun j ↦ (δ j).ρ))
      (τ.comp (cartanProductFactorFirst G i).toMonoidHom) := by
  intro δ P τ
  let p := (splitFactorProductGroupEquiv G i).toMonoidHom
  let p₀ := (MonoidHom.fst P (G i)).comp p
  let pᵢ := (MonoidHom.snd P (G i)).comp p
  have hF : (fun j : ({i}ᶜ : Set ι) ↦ δ j) = δ₀ := funext
    (fun j ↦ Function.subtypeNeLift_of_neq (M := fun k ↦ FDRep ℂ (G k)) i δ₀ δᵢ j j.property)
  have hD : δ i = δᵢ := Function.subtypeNeLift_self (M := fun k ↦ FDRep ℂ (G k)) i δ₀ δᵢ
  have h (F : ∀ j : ({i}ᶜ : Set ι), FDRep ℂ (G j)) (D : FDRep ℂ (G i))
      (hF' : F = δ₀) (hD' : D = δᵢ) :
      Representation.Equiv
        (Representation.tprod ((externalPiTensorProduct (fun j ↦ (F j).ρ)).comp p₀)
          (D.ρ.comp pᵢ))
        (τ.comp (cartanProductFactorFirst G i).toMonoidHom) := by
    subst F
    subst D
    let e := (TensorProduct.congr a.toLinearEquiv (LinearEquiv.refl ℂ δᵢ)).trans
      (TensorProduct.comm ℂ η δᵢ)
    refine Representation.Equiv.mk e (fun g ↦ ?_)
    apply TensorProduct.ext'
    intro v w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.tprod_apply,
      MonoidHom.comp_apply, TensorProduct.map_tmul, e, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.comm_tmul]
    change δᵢ.ρ (g i) w ⊗ₜ[ℂ] a (externalPiTensorProduct (fun j ↦ (δ₀ j).ρ)
        (fun j : ({i}ᶜ : Set ι) ↦ g j) v) =
      δᵢ.ρ (g i) w ⊗ₜ[ℂ] η.ρ (fun j : ({i}ᶜ : Set ι) ↦ g j) (a v)
    exact congrArg (fun y : η ↦ δᵢ.ρ (g i) w ⊗ₜ[ℂ] y)
      (a.toIntertwiningMap.isIntertwining _ _ (fun j ↦ g j) v)
  exact (externalPiTensorProduct_splitFactorEquiv (fun j ↦ (δ j).ρ) i).trans
    (h (fun j ↦ δ j) (δ i) hF hD)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
private theorem exists_externalPiTensorProduct_equiv_small
    {ι : Type*} [Finite ι] {G : ι → Type*} [∀ j, Group (G j)] [∀ j, Finite (G j)]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (∀ j, G j) V) [IsIrreducible τ] :
    ∃ (δ : ∀ j, FDRep ℂ (G j)), (∀ j, IsIrreducible (δ j).ρ) ∧
      Nonempty (Representation.Equiv (externalPiTensorProduct (fun j ↦ (δ j).ρ)) τ) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card ι = n := ⟨_, rfl⟩
  induction n generalizing ι V with
  | zero =>
    let : IsEmpty ι := (Nat.card_eq_zero.1 hn).resolve_right <| Finite.not_infinite inferInstance
    let δ (j : ι) : FDRep ℂ (G j) := isEmptyElim j
    let ρ := externalPiTensorProduct (fun j ↦ (δ j).ρ)
    let e := PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun j ↦ ↥(δ j)) ι
    let : Nontrivial τ.asModule := IsSimpleModule.nontrivial ℂ[∀ j, G j] τ.asModule
    let : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let m : ℂ →ₗ[ℂ] V := LinearMap.id.smulRight v
    let f : ρ.IntertwiningMap τ :=
      ⟨m.comp e.toLinearMap, fun g ↦ by
        have h : g = 1 := Subsingleton.elim _ _
        simp only [h, map_one, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]⟩
    have hi : Function.Injective f := (smul_left_injective ℂ hv).comp e.injective
    have hf : f ≠ 0 := by
      intro h
      have he : m (e (e.symm 1)) = 0 := DFunLike.congr_fun h (e.symm 1)
      rw [e.apply_symm_apply] at he
      exact hv (by simpa [m] using he)
    exact ⟨δ, isEmptyElim, ⟨f.ofBijective ⟨hi, (IsIrreducible.surjective_or_eq_zero f).resolve_right hf⟩⟩⟩
  | succ n ih =>
    let : Nonempty ι := ((Nat.card_pos_iff (α := ι)).1 (by omega)).1
    let i : ι := Classical.arbitrary ι
    let J := ({i}ᶜ : Set ι)
    let P := ∀ j : J, G j
    let e := cartanProductFactorFirst G i
    let τ' := τ.comp e.symm.toMonoidHom
    let : IsIrreducible τ' :=
      (irreducible_comp_surjective_iff e.symm.toMonoidHom e.symm.surjective τ).mpr inferInstance
    let : Nontrivial τ.asModule := IsSimpleModule.nontrivial ℂ[∀ j, G j] τ.asModule
    let : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
    obtain ⟨δᵢ, f, hδᵢ, hf⟩ :=
      exists_irreducible_fdRep_intertwiner_of_finite (τ'.comp (MonoidHom.inl (G i) P))
    let : IsIrreducible δᵢ.ρ := hδᵢ
    obtain ⟨η, hη, ⟨b⟩⟩ := exists_externalTensorProduct_equiv_of_finiteDimensional_irreducible δᵢ.ρ τ' f hf
    let : IsIrreducible η.ρ := hη
    have hJ : Nat.card J = n := Set.ncard_compl_of_ncard_eq_add _ (by simpa [J] using hn)
    obtain ⟨δ₀, hδ₀, ⟨a⟩⟩ := ih η.ρ hJ
    let δ : ∀ j, FDRep ℂ (G j) := Function.subtypeNeLift i δ₀ δᵢ
    let c := reassemblePiCartanTensor i δ₀ δᵢ η a
    let τ₀ := Representation.tprod (δᵢ.ρ.comp (MonoidHom.fst (G i) P))
      (η.ρ.comp (MonoidHom.snd (G i) P))
    let d : Representation.Equiv (τ₀.comp e.toMonoidHom) τ :=
      Representation.Equiv.mk b.toLinearEquiv (fun g ↦ by
        have h := b.isIntertwining' (e g)
        change b.toLinearEquiv.toLinearMap.comp (τ₀ (e g)) =
          (τ (e.symm (e g))).comp b.toLinearEquiv.toLinearMap at h
        rwa [e.symm_apply_apply] at h)
    refine ⟨δ, ?_, ⟨c.trans d⟩⟩
    intro j
    by_cases hj : j = i
    · subst j
      rw [show δ i = δᵢ from Function.subtypeNeLift_self (M := fun k ↦ FDRep ℂ (G k)) i δ₀ δᵢ]
      exact hδᵢ
    · let k : J := ⟨j, hj⟩
      have h : δ j = δ₀ k :=
        Function.subtypeNeLift_of_neq (M := fun l ↦ FDRep ℂ (G l)) i δ₀ δᵢ k k.property
      rw [h]
      exact hδ₀ k

set_option backward.isDefEq.respectTransparency false in
/-- Every irreducible finite-dimensional representation of a finite
product of finite groups is the external tensor of irreducible
finite-dimensional representations of the factors.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_externalPiTensorProduct_equiv_of_irreducible
    {ι : Type*} [Finite ι] {G : ι → Type*} [∀ j, Group (G j)] [∀ j, Finite (G j)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (∀ j, G j) V) [IsIrreducible τ] :
    ∃ (δ : ∀ j, FDRep ℂ (G j)), (∀ j, IsIrreducible (δ j).ρ) ∧
      Nonempty (Representation.Equiv (externalPiTensorProduct (fun j ↦ (δ j).ρ)) τ) := by
  let W := Fin (Module.finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] W := (Module.finBasis ℂ V).equivFun
  let ρ : Representation ℂ (∀ j, G j) W := (e.conjAlgEquiv ℂ).toMonoidHom.comp τ
  let a : Representation.Equiv ρ τ := Representation.Equiv.mk e.symm (fun g ↦ by
    apply LinearMap.ext
    intro x
    change e.symm (e (τ g (e.symm x))) = _
    exact e.symm_apply_apply _)
  let : IsIrreducible ρ := irreducible_of_representationEquiv a
  obtain ⟨δ, hδ, ⟨b⟩⟩ := exists_externalPiTensorProduct_equiv_small ρ
  exact ⟨δ, hδ, ⟨b.trans a⟩⟩

end Langlands.RealCoveringGroups
