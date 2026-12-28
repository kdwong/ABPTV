import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductIrreducibility
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Irreducible

/-! # Irreducibility of external tensor products of group representations -/

noncomputable section

open Representation
open scoped TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The external tensor product of two finite-dimensional irreducible
complex representations is irreducible.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem irreducible_externalTensorProduct {G H U V : Type*} [Group G] [Group H]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G U) (σ : Representation ℂ H V)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    Representation.IsIrreducible (Representation.tprod (ρ.comp (MonoidHom.fst G H))
      (σ.comp (MonoidHom.snd G H))) := by
  let τ := Representation.tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  let : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[H] σ.asModule
  let : Nontrivial U := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  let : Nontrivial V := σ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  have ht : u ⊗ₜ[ℂ] v ≠ 0 := by
    intro hz
    have h := congrArg (fun z : U ⊗[ℂ] V ↦
      TensorProduct.rid ℂ U (TensorProduct.map LinearMap.id l z)) hz
    exact hu (by simpa [hl] using h)
  have hbot : (⊥ : Subrepresentation τ) ≠ ⊤ := by
    intro hh
    have hm : u ⊗ₜ[ℂ] v ∈ (⊥ : Subrepresentation τ) := hh ▸ Set.mem_univ _
    exact ht hm
  let : Nontrivial (Subrepresentation τ) := ⟨⟨⊥, ⊤, hbot⟩⟩
  change Representation.IsIrreducible τ
  apply IsSimpleOrder.of_forall_eq_top
  intro S hS
  have hEnd (f : Module.End ℂ[G] ρ.asModule) : ∃ c : ℂ, ∀ u, f u = c • u := by
    obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).surjective f
    exact ⟨c, fun _ ↦ rfl⟩
  have hleft (a : ℂ[G]) (x : U ⊗[ℂ] V) (hx : x ∈ S.toSubmodule) :
      ((ρ.asAlgebraHom a).rTensor V) x ∈ S.toSubmodule := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, LinearMap.rTensor_add, LinearMap.add_apply]
      exact S.toSubmodule.add_mem ha hb
    | single g c =>
      rw [Representation.asAlgebraHom_single, LinearMap.rTensor_smul, LinearMap.smul_apply]
      apply S.toSubmodule.smul_mem c
      have h := S.apply_mem_toSubmodule (g, 1) hx
      change TensorProduct.map (ρ g) (σ 1) x ∈ S.toSubmodule at h
      rw [map_one] at h
      exact h
  have hright (a : ℂ[H]) (x : U ⊗[ℂ] V) (hx : x ∈ S.toSubmodule) :
      ((σ.asAlgebraHom a).lTensor U) x ∈ S.toSubmodule := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, LinearMap.lTensor_add, LinearMap.add_apply]
      exact S.toSubmodule.add_mem ha hb
    | single h c =>
      rw [Representation.asAlgebraHom_single, LinearMap.lTensor_smul, LinearMap.smul_apply]
      apply S.toSubmodule.smul_mem c
      have hh := S.apply_mem_toSubmodule (1, h) hx
      change TensorProduct.map (ρ 1) (σ h) x ∈ S.toSubmodule at hh
      rw [map_one] at hh
      exact hh
  rcases eq_bot_or_eq_top_of_tensor_invariant (A := ℂ[G]) (B := ℂ[H])
      (V := ρ.asModule) (W := σ.asModule) hEnd S.toSubmodule hleft hright with h | h
  · exact (hS (Subrepresentation.toSubmodule_injective h)).elim
  · exact Subrepresentation.toSubmodule_injective h

end Langlands.RealCoveringGroups
