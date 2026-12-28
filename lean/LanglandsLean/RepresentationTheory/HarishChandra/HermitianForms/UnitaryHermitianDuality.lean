import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDual
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDuality
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealDirectionsSpan

/-! # Hermitian self-duality of irreducible unitarizable modules -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped ComplexConjugate TensorProduct

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C K V W L : Type*} [Group C] [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Module ℝ W] [IsScalarTower ℝ ℂ W]
  {r : C →* K} {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {σ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ End ℂ V}
  {τ : Representation ℂ K W} {d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ End ℂ W}

local notation "U₀" => (Set.range fun X : L ↦ (1 : ℂ) ⊗ₜ[ℝ] X)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {P : HarishChandraPair K (ℂ ⊗[ℝ] L)}

set_option maxHeartbeats 1600000 in
/-- A positive form on an irreducible admissible module realizes a Hermitian duality.

Blueprint: harish_chandra.unitary_hermitian_duality
-/
theorem unitary_hermitian_duality [(joint τ d).IsIrreducible]
    (h : IsUnitarizableHarishChandraModule P r τ d) (hr : P.group.Dense r) :
    ∃ D : W ≃ₗ⋆[ℂ] (finitePart τ.dual).toSubmodule,
      IsHermitianDuality r U₀ τ d τ d D ∧ ∀ v, v ≠ 0 → 0 < ((D v).val v).re := by
  obtain ⟨B,hB,hp⟩ := (isUnitarizableHarishChandraModule_iff P r τ d).mp h
  have : Nontrivial W := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (FreeMonoid (K ⊕ (ℂ ⊗[ℝ] L)))) (joint τ d).asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : W)
  have hn : B v v ≠ 0 := fun he ↦ (hp v hv).ne' (by rw [he,Complex.zero_re])
  have hd (f : P.group.Coord) (hf : ∀ k, P.group.point (r k) f = 0) : f = 0 :=
    hr (fun k ↦ (hf k).trans (map_zero _).symm)
  have hi : IsInvariantSesquilinear r U₀ τ d B := by
    refine ⟨hB.2.1.2.1,?_⟩
    rintro _ ⟨X,rfl⟩
    exact hB.2.1.2.2 X
  obtain ⟨T,hs,ht,_⟩ := contragredient_of_sesquilinear h.1.1 h.1.2.1 hd B hi.compact
    ⟨v,v,hn⟩ (real_directions_span L) hi.lie
  have hinj : Function.Injective T := by
    intro x y hxy
    by_contra he
    have hz := (ht (x-y)).symm
    rw [map_sub T,hxy,sub_self] at hz
    exact (hp _ (sub_ne_zero.mpr he)).ne' (by rw [hz]; rfl)
  refine ⟨LinearEquiv.ofBijective T ⟨hinj,hs⟩,⟨?_,?_⟩,?_⟩
  · intro k x y
    change (T _).val _ = (T x).val y
    rw [ht,ht,hi.compact]
  · intro X hX x y
    change (T _).val _ + (T x).val _ = 0
    rw [ht,ht,hi.lie X hX]
  intro x hx
  change 0 < ((T x).val x).re
  rw [ht]
  exact hp _ hx

end Langlands.HarishChandra
