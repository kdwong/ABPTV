import LanglandsLean.AlgebraicGeometry.Comodule
import LanglandsLean.AlgebraicGroups.LinearAlgebraicGroups.InvariantDerivations
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionAlgebra
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointRepresentationClasses
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # Algebraic Harish-Chandra pairs and modules

The group can be disconnected. Its Lie algebra is the Lie algebra of
left-invariant derivations on the coordinate ring. A rational representation
has locally finite action and regular matrix coefficients. The differential
of a coefficient is evaluated at the counit.
-/

noncomputable section

open Langlands.AlgebraicGeometry Langlands.LinearAlgebraicGroups
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The complex points of an affine algebraic group, with their coordinate
Hopf algebra. Evaluation separates functions, so the coordinate ring is reduced.

Blueprint: unitary_shimura.harish_chandra_modules
-/
structure ComplexAffineGroup (K : Type*) [Group K] where
  Coord : Type
  [ring : CommRing Coord]
  [hopf : HopfAlgebra ℂ Coord]
  finiteType : Algebra.FiniteType ℂ Coord
  point : K ≃ (Coord →ₐ[ℂ] ℂ)
  point_one : point 1 = Bialgebra.counitAlgHom ℂ Coord
  point_mul (k l : K) (f : Coord) :
    point (k * l) f = point k (TensorProduct.rid ℂ Coord
      ((point l).toLinearMap.lTensor Coord (Coalgebra.comul f)))
  separates {f g : Coord} : (∀ k, point k f = point k g) → f = g

attribute [instance] ComplexAffineGroup.ring ComplexAffineGroup.hopf

namespace ComplexAffineGroup

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  (G : ComplexAffineGroup K)

/-- The Lie algebra of the algebraic group. -/
abbrev Lie := leftInvariantDerivations ℂ G.Coord

/-- The value at the identity of a left-invariant derivation. -/
def tangent (Y : G.Lie) : G.Coord →ₗ[ℂ] ℂ :=
  Coalgebra.counit ∘ₗ Y.val.toLinearMap

attribute [local instance] counitAlgebra in
theorem tangent_apply (Y : G.Lie) (a : G.Coord) :
    G.tangent Y a = evaluateDerivationAtIdentity ℂ G.Coord Y.val a := rfl

/-- A regular function on the complex points. -/
def Regular (f : K → ℂ) : Prop := ∃ a : G.Coord, ∀ k, G.point k a = f k

/-- Every vector lies in a finite-dimensional invariant subspace, and
every matrix coefficient is regular on the whole group.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def IsRational (ρ : Representation ℂ K V) : Prop :=
  IsLocallyFinite ρ ∧
  ∀ (v : V) (l : V →ₗ[ℂ] ℂ), G.Regular fun k ↦ l (ρ k v)

/-- Finiteness of the multiplicities of all irreducible rational types.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def FiniteMultiplicities (ρ : Representation ℂ K V) : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (τ : Representation ℂ K U), G.IsRational τ → Representation.IsIrreducible τ →
      Module.Finite ℂ (τ.IntertwiningMap ρ)

/-- Complete reducibility of finite-dimensional rational representations,
the characteristic-zero criterion for reductivity.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def IsReductive : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (τ : Representation ℂ K U), G.IsRational τ → Representation.IsSemisimpleRepresentation τ

/-- Algebraic differentiation in the direction of a tangent vector.
Each scalar coefficient is differentiated in the coordinate ring.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def HasDifferential (ρ : Representation ℂ K V) (Y : G.Lie) (T : Module.End ℂ V) : Prop :=
  ∀ (v : V) (l : V →ₗ[ℂ] ℂ), ∃ a : G.Coord,
    (∀ k, G.point k a = l (ρ k v)) ∧ G.tangent Y a = l (T v)

theorem contraction_coefficient (t : V ⊗[ℂ] G.Coord)
    (l : V →ₗ[ℂ] ℂ) (p : G.Coord →ₗ[ℂ] ℂ) :
    p (TensorProduct.lid ℂ G.Coord (l.rTensor G.Coord t)) =
      l (TensorProduct.rid ℂ V (p.lTensor V t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem finite_tensor_image (t : V ⊗[ℂ] G.Coord) :
    ∃ S : Submodule ℂ V, Module.Finite ℂ S ∧
      ∀ p : G.Coord →ₗ[ℂ] ℂ, TensorProduct.rid ℂ V (p.lTensor V t) ∈ S := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, by simp⟩
  | tmul v a =>
    refine ⟨Submodule.span ℂ {v}, inferInstance, fun p ↦ ?_⟩
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  | add x y hx hy =>
    obtain ⟨S, hS, hs⟩ := hx
    obtain ⟨T, hT, ht⟩ := hy
    refine ⟨S ⊔ T, inferInstance, fun p ↦ ?_⟩
    rw [map_add, map_add]
    exact Submodule.mem_sup.mpr ⟨_, hs p, _, ht p, rfl⟩

/-- Local finiteness may be checked by bounding each orbit in an arbitrary
finite-dimensional subspace, without assuming invariance of that subspace. -/
theorem locallyFinite_of_orbits {ρ : Representation ℂ K V}
    (h : ∀ v, ∃ S : Submodule ℂ V, Module.Finite ℂ S ∧ ∀ k, ρ k v ∈ S) :
    IsLocallyFinite ρ := by
  intro v
  obtain ⟨S, hS, hs⟩ := h v
  let M := Submodule.span ℂ (Set.range fun k ↦ ρ k v)
  have mem (k : K) : ρ k v ∈ M := Submodule.subset_span ⟨k, rfl⟩
  have le : M ≤ S := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hs k)
  have stable (k : K) : M ≤ M.comap (ρ k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact (show ρ k (ρ l v) ∈ M by simpa only [map_mul, Module.End.mul_apply] using mem (k*l))
  refine ⟨⟨M, fun k _ hx ↦ stable k hx⟩, ?_, Module.Finite.of_injective
    (Submodule.inclusion le) (Submodule.inclusion_injective le)⟩
  change v ∈ M
  simpa using mem 1

/-- A coaction gives a rational representation on the complex points, even
when the vector space is infinite dimensional.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem isRational_of_coaction {ρ : Representation ℂ K V}
    (δ : Comodule ℂ G.Coord V)
    (h : ∀ k, δ.contraction (G.point k).toLinearMap = ρ k) :
    G.IsRational ρ := by
  constructor
  · apply locallyFinite_of_orbits
    intro v
    obtain ⟨S, hS, hs⟩ := G.finite_tensor_image (δ.coaction v)
    refine ⟨S, hS, fun k ↦ ?_⟩
    rw [← h k]
    exact hs (G.point k).toLinearMap
  · intro v l
    refine ⟨TensorProduct.lid ℂ G.Coord (l.rTensor G.Coord (δ.coaction v)), fun k ↦ ?_⟩
    change _ = l (ρ k v)
    rw [← h k]
    exact G.contraction_coefficient (δ.coaction v) l (G.point k).toLinearMap

/-- For an action supplied by a coaction, the differential is contraction
of the second tensor factor against the derivation at the counit.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem hasDifferential_of_coaction {ρ : Representation ℂ K V}
    (δ : Comodule ℂ G.Coord V)
    (h : ∀ k, δ.contraction (G.point k).toLinearMap = ρ k) (Y : G.Lie) :
    G.HasDifferential ρ Y (δ.contraction (G.tangent Y)) := by
  intro v l
  refine ⟨TensorProduct.lid ℂ G.Coord (l.rTensor G.Coord (δ.coaction v)), ?_,
    G.contraction_coefficient (δ.coaction v) l _⟩
  intro k
  rw [← h k]
  exact G.contraction_coefficient (δ.coaction v) l (G.point k).toLinearMap

theorem differential_unique {ρ : Representation ℂ K V} {Y : G.Lie} {S T : Module.End ℂ V}
    (hS : G.HasDifferential ρ Y S) (hT : G.HasDifferential ρ Y T) : S = T := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨a, ha, h⟩ := hS v l
  obtain ⟨b, hb, h'⟩ := hT v l
  have he := G.separates fun k ↦ (ha k).trans (hb k).symm
  rw [map_sub, ← h, ← h', he, sub_self]

/-- Conjugation on the algebraic tangent space, expressed by pullback of
regular functions. -/
def IsConjugateTangent (k : K) (Y Z : G.Lie) : Prop :=
  ∀ f : G.Coord, ∃ b : G.Coord,
    (∀ x, G.point x b = G.point (k * x * k⁻¹) f) ∧ G.tangent Y b = G.tangent Z f

end ComplexAffineGroup

/-- An algebraic Harish-Chandra pair with an equivariant Lie embedding and
the prescribed infinitesimal adjoint action.

Blueprint: unitary_shimura.harish_chandra_modules
-/
structure HarishChandraPair (K g : Type*) [Group K] [LieRing g] [LieAlgebra ℂ g] where
  group : ComplexAffineGroup K
  reductive : group.IsReductive
  finite : FiniteDimensional ℂ g
  embedding : group.Lie →ₗ⁅ℂ⁆ g
  injective : Function.Injective embedding
  adjoint : Representation ℂ K g
  rational : group.IsRational adjoint
  map_lie (k : K) (X Y : g) : adjoint k ⁅X, Y⁆ = ⁅adjoint k X, adjoint k Y⁆
  equivariant (k : K) (Y : group.Lie) :
    ∃ Z : group.Lie, group.IsConjugateTangent k Y Z ∧ embedding Z = adjoint k (embedding Y)
  differential (Y : group.Lie) :
    group.HasDifferential adjoint Y (LieAlgebra.ad ℂ g (embedding Y))

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] (P : HarishChandraPair K g)
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- A rational group action and a compatible Lie action of the algebraic pair.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def IsGKModule : Prop :=
  P.group.IsRational ρ ∧
  (∀ k X v, ρ k (σ X v) = σ (P.adjoint k X) (ρ k v)) ∧
  ∀ Y, P.group.HasDifferential ρ Y (σ (P.embedding Y))

/-- A Harish-Chandra module is an admissible, finitely generated algebraic
module for the pair. Multiplicities are taken for the entire group.

Blueprint: unitary_shimura.harish_chandra_modules
-/
def IsHarishChandraModule : Prop :=
  IsGKModule P ρ σ ∧ P.group.FiniteMultiplicities ρ ∧ IsFinitelyGeneratedLieAction σ

/-- For a simple joint action the enveloping algebra generates the module
from the finite-dimensional group span of any nonzero vector.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem isHarishChandraModule_iff_of_simple
    (hs : IsSimpleModule (jointActionAlgebra ρ σ) V) :
    IsHarishChandraModule P ρ σ ↔ IsGKModule P ρ σ ∧ P.group.FiniteMultiplicities ρ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h, ha⟩ ↦ ⟨h, ha, ?_⟩⟩
  have he : jointActionModuleLieHom ρ σ V = σ := by ext X v; rfl
  rw [← he]
  exact isFinitelyGeneratedLieAction_jointActionModuleLieHom_of_simple ρ σ
    (fun k X ↦ ⟨P.adjoint k X, LinearMap.ext (h.2.1 k X)⟩)
    (by rw [algebraActionRepresentation_jointActionCompactHom]; exact h.1.1)

/-- The matrix-coefficient and coaction descriptions give exactly the
same compatibility conditions for the two actions.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem isGKModule_iff_of_coaction
    (δ : Comodule ℂ P.group.Coord V)
    (h : ∀ k, δ.contraction (P.group.point k).toLinearMap = ρ k) :
    IsGKModule P ρ σ ↔
      (∀ k X v, ρ k (σ X v) = σ (P.adjoint k X) (ρ k v)) ∧
      ∀ Y, δ.contraction (P.group.tangent Y) = σ (P.embedding Y) := by
  constructor
  · intro hGK
    exact ⟨hGK.2.1, fun Y ↦ P.group.differential_unique
      (P.group.hasDifferential_of_coaction δ h Y) (hGK.2.2 Y)⟩
  · rintro ⟨hc, hd⟩
    refine ⟨P.group.isRational_of_coaction δ h, hc, fun Y ↦ ?_⟩
    rw [← hd]
    exact P.group.hasDifferential_of_coaction δ h Y

end Langlands.RealCoveringGroups
