import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CartanParameterComplexification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ReflectionCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CartanMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductUnitarity

/-! # Construction of the Cartan matrices in the original multiplicity

The real root representation, its complex Cartan realization, the literal
Killing-form multiplicity embedding, and orthonormal coordinates are
constructed together. Thus the matrix realization required by the FPP
argument is obtained from the actual split Cartan. This belongs to task 11.
-/

noncomputable section

open LieAlgebra LieModule Module Matrix Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

local notation "R[" S "," z "]" =>
  LinearMap.toMatrix' (normalizedWeylFactor (Matrix.toLin' S) z)

local notation "CM[" A "," K "," μ "]" =>
  CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The Cartan part of the original spherical compact multiplicity has
an injective equivariant realization of the real parameter representation.
Its complex coordinates are orthonormal for the original multiplicity
form, and its normalized simple matrices are the actual Cartan factors.

Blueprint: unitary_shimura.spherical_fpp
-/
theorem exists_original_cartan_coordinates
    {G L : Type*} [Group G] [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (A K : Subgroup G) (a : LieSubalgebra ℝ L)
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (μ : Representation ℂ K (ℂ ⊗[ℝ] L))
    (hbracket : ∀ k x y, μ k ⁅x,y⁆ = ⁅μ k x, μ k y⁆)
    (hfix : ∀ m : ↥(A ⊓ K), ∀ H : complexifiedLieSubalgebra a,
      μ (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K) m) (H : ℂ ⊗[ℝ] L) =
        (H : ℂ ⊗[ℝ] L))
    (c : InnerProductSpace.Core ℂ CM[A,K,μ]) :
    let h := complexifiedLieSubalgebra a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    let d := Module.finrank ℂ h
    ∃ (f : a.root ≃ h.root) (i : h →ₗ[ℂ] CM[A,K,μ])
      (o : (Fin d → ℂ) ≃ₗ[ℂ] h)
      (ρ : (IsKilling.rootSystem a).weylGroup →* Matrix (Fin d) (Fin d) ℂ)
      (j : Dual ℝ a →ₗ[ℝ] (Fin d → ℂ))
      (J : (Fin d → ℂ) →ₗ[ℂ] CM[A,K,μ]),
      (∀ (α : a.root) (X : a) (Z : h),
        (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) → (f α).1 Z = (α.1 X : ℂ)) ∧
      (∀ α : a.root, ((IsKilling.coroot (f α).1 : h) : ℂ ⊗[ℝ] L) =
        (1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot α.1 : a) : L)) ∧
      Function.Injective i ∧
      (∀ H X, i H X = killingForm ℂ (ℂ ⊗[ℝ] L) (H : ℂ ⊗[ℝ] L) X) ∧
      J = i.comp o.toLinearMap ∧ Function.Injective J ∧ Function.Injective j ∧
      (∀ w q, ρ w *ᵥ j q = j (w • q)) ∧
      (∀ x y, c.inner (J x) (J y) = star x ⬝ᵥ y) ∧
      ∀ β z x, J (R[ρ (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) β),z] *ᵥ x) =
        i (normalizedWeylFactor ((IsKilling.rootSystem h).coreflection (f β)).toLinearMap z (o x)) := by
  classical
  intro h
  let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  intro d
  obtain ⟨i, hi, hiv⟩ := exists_cartan_compact_multiplicity_embedding A K h μ hbracket hfix
  let ch := pullbackInnerProduct c i hi
  obtain ⟨f, e, hf, hc, _, href⟩ := exists_cartan_parameter_complexification a
  let P := IsKilling.rootSystem a
  let σc : Representation ℂ P.weylGroup (ℂ ⊗[ℝ] Dual ℝ a) :=
    (Module.End.baseChangeHom ℝ ℂ (Dual ℝ a)).toMonoidHom.comp P.weylGroupRootRep
  obtain ⟨o, ρ, j, hj, hρj, hmetric, _, hnorm⟩ :=
    exists_reflection_orthonormal_coordinates P.weylGroupRootRep e ch
  let J := i.comp o.toLinearMap
  refine ⟨f, i, o, ρ, j, J, hf, hc, hi, hiv, rfl, hi.comp o.injective, hj, hρj, hmetric, ?_⟩
  intro β z x
  have hr : P.weylGroupRootRep (RootPairing.weylGroup.ofIdx P β) =
      (P.reflection β).toLinearMap := by
    apply LinearMap.ext
    intro q
    change RootPairing.weylGroup.ofIdx P β • q = P.reflection β q
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]
  have heq : (e.conjAlgEquiv ℂ) (σc (RootPairing.weylGroup.ofIdx P β)) =
      ((IsKilling.rootSystem h).coreflection (f β)).toLinearMap := by
    apply LinearMap.ext
    intro H
    obtain ⟨v, rfl⟩ := e.surjective H
    change e (σc (RootPairing.weylGroup.ofIdx P β) (e.symm (e v))) = _
    rw [e.symm_apply_apply]
    change e ((P.weylGroupRootRep (RootPairing.weylGroup.ofIdx P β)).baseChange ℂ v) = _
    rw [hr]
    exact href β v
  change i (o (R[ρ (RootPairing.weylGroup.ofIdx P β),z] *ᵥ x)) = _
  rw [hnorm, heq]

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_original_cartan_coordinates
