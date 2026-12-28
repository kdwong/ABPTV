import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularVectors
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom

/-! # Regular specializations of morphisms in the compact realization -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω K g V W Z : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {π : Representation ℂ K Z}
  (R : Subalgebra ℂ (Ω → ℂ)) (S : Set Ω) (x : Ω)
  (σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V) (δ : Ω → g →ₗ⁅ℂ⁆ End ℂ W) (ε : Ω → g →ₗ⁅ℂ⁆ End ℂ Z)

/-- A simultaneous intertwiner which occurs as a regular value of a family
of compact intertwiners infinitesimally equivariant on S.

Blueprint: harish_chandra.regular_specialization
-/
def IsRegularSpecialization (U : Hom ρ (σ x) τ (δ x)) : Prop :=
  ∃ A : Ω → ρ.IntertwiningMap τ,
    (∀ z ∈ S, ∀ X v, A z (σ z X v) = δ z X (A z v)) ∧
    ∀ v (f : Dual ℂ W), HasRegularValue R S x (fun z ↦ f (A z v)) (f (U v))

namespace IsRegularSpecialization

/-- The identity family.

Blueprint: harish_chandra.regular_specialization
-/
theorem identity : IsRegularSpecialization R S x σ σ (IntertwiningMap.id (joint ρ (σ x))) :=
  ⟨fun _ ↦ IntertwiningMap.id ρ, fun _ _ _ _ ↦ rfl, fun v f ↦ HasRegularValue.const (f v)⟩

variable {R S x σ δ ε} {U : Hom ρ (σ x) τ (δ x)} {T : Hom τ (δ x) π (ε x)}

/-- Multiplication by a scalar independent of the parameter.

Blueprint: harish_chandra.regular_specialization
-/
theorem smul (h : IsRegularSpecialization R S x σ δ U) (c : ℂ) :
    IsRegularSpecialization R S x σ δ (c • U) := by
  obtain ⟨A,ha,hu⟩ := h
  refine ⟨fun z ↦ c • A z, fun z hz X v ↦ ?_,fun v f ↦ ?_⟩
  · change c • A z (σ z X v) = δ z X (c • A z v)
    rw [ha z hz,map_smul]
  · change HasRegularValue R S x (fun z ↦ f (c • A z v)) (f (c • U v))
    simp only [map_smul,smul_eq_mul]
    exact (HasRegularValue.const c).mul (hu v f)

/-- Composition at the specialization point agrees with specialization
of the composite, by finite multiplicities of the intermediate module.

Blueprint: harish_chandra.regular_specialization
-/
theorem comp (hT : IsRegularSpecialization R S x δ ε T)
    (hU : IsRegularSpecialization R S x σ δ U)
    {G : ComplexAffineGroup K} (hG : G.IsReductive)
    (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities τ) :
    IsRegularSpecialization R S x σ ε (T.comp U) := by
  obtain ⟨A,hA,hU⟩ := hU
  obtain ⟨B,hB,hT⟩ := hT
  refine ⟨fun z ↦ (B z).comp (A z),fun z hz X v ↦ ?_,fun v f ↦ ?_⟩
  · change B z (A z (σ z X v)) = ε z X (B z (A z v))
    rw [hA z hz,hB z hz]
  · obtain ⟨D,hd,he⟩ := finite_images hG ha hr v
    exact regular_pairing (fun z ↦ A z v) (fun z ↦ f.comp (B z).toLinearMap)
      (U v) (f.comp T.toLinearMap) ⟨D,hd,fun z ↦ he (A z)⟩ (hU v) (fun w ↦ hT w f)

end IsRegularSpecialization

end Langlands.HarishChandra
