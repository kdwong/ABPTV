import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.OriginalCartanWeyl
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.HomogeneousChevalleyLifting
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexPositiveRootSpaces

/-!
# Infinitesimal characters of the original normalized parameters

The original inducing shift and Weyl orbits are compared with the
intrinsic opposite Harish–Chandra projection.
-/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Lhat L A : Type*} [LieRing Lhat] [LieAlgebra ℝ Lhat] [FiniteDimensional ℝ Lhat]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  [AddCommGroup A] [Module ℝ A]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1450000 in
/-- The normalized original parameters have the same infinitesimal
character precisely when they lie in the same original Weyl orbit.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem original_normalized_infinitesimalCharacters_eq_iff_weylOrbit
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (Hhat : a.comap r.toLieHom) (hH : r (Hhat : Lhat) = (H : L))
    (eA : a.comap r.toLieHom ≃ₗ[ℝ] A) (c : A ≃ₗ[ℝ] a)
    (hcoords : ∀ X : a.comap r.toLieHom, (c (eA X) : L) = r (X : Lhat))
    (HC : complexifiedLieSubalgebra (a.comap r.toLieHom))
    (hHC : (HC : ℂ ⊗[ℝ] Lhat) = 1 ⊗ₜ[ℝ] (Hhat : Lhat)) :
    let b := a.comap r.toLieHom
    let h := complexifiedLieSubalgebra b
    let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let g := ℂ ⊗[ℝ] Lhat
    let U := UniversalEnvelopingAlgebra ℂ g
    let ι := UniversalEnvelopingAlgebra.ι ℂ
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.toLinearMap)
    let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
    let P := IsKilling.rootSystem a
    let : MulAction P.weylGroup (A →ₗ[ℝ] ℂ) := originalComplexInducingParameterAction a c.symm
    ∀ (pHC : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h),
      (∀ z : Subalgebra.center ℂ U, (z : U) -
        UniversalEnvelopingAlgebra.lift ℂ (ι.comp h.incl) (pHC z) ∈
          Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra h HC) (v : U),
            u = ι (X : g) * v}) →
      ∀ (ν ν' : A →ₗ[ℝ] ℂ) (χ χ' : h →ₗ⁅ℂ⁆ ℂ),
        (∀ (X : b) (Z : h), (Z : g) = 1 ⊗ₜ[ℝ] (X : Lhat) → χ Z = (ν + ρ) (eA X)) →
        (∀ (X : b) (Z : h), (Z : g) = 1 ⊗ₜ[ℝ] (X : Lhat) → χ' Z = (ν' + ρ) (eA X)) →
        ((UniversalEnvelopingAlgebra.lift ℂ χ).comp pHC =
          (UniversalEnvelopingAlgebra.lift ℂ χ').comp pHC ↔
          ∃ w : P.weylGroup, ν = w • ν') := by
  classical
  intro b h hCartanReal hCartanComplex g U ι roots ρ P inst
  let : IsTriangularizable ℝ b Lhat := isTriangularizable_comap_lieEquiv r a
  let : IsKilling ℝ Lhat := r.symm.isKilling
  let : IsKilling ℂ g := isKilling_complexification
  let Q := IsKilling.rootSystem h
  let ρC : Module.Dual ℂ h := (1 / 2 : ℂ) •
    ∑ β ∈ Finset.univ.filter (fun β : h.root ↦ 0 < (β.1 HC).re), Q.root β
  have hρ (X : b) (Z : h) (hZ : (Z : g) = 1 ⊗ₜ[ℝ] (X : Lhat)) : ρC Z = ρ (eA X) :=
    intrinsic_halfSum_eq_normalized_halfSum_on_real_cartan r a H Hhat hH eA c hcoords HC hHC X Z hZ
  have hregC : ∀ β : h.root, (β.1 HC).re ≠ 0 :=
    complexified_cartan_root_regular_of_real b Hhat HC hHC (regular_comap_lieEquiv r a H Hhat hH hreg)
  let F := complexifiedCartanParameterRestriction b eA
  have hparam (ν : A →ₗ[ℝ] ℂ) (χ : h →ₗ⁅ℂ⁆ ℂ)
      (hχ : ∀ (X : b) (Z : h), (Z : g) = 1 ⊗ₜ[ℝ] (X : Lhat) → χ Z = (ν + ρ) (eA X)) :
      F (χ.toLinearMap - ρC) = ν := by
    ext x
    let X := eA.symm x
    let Z := realTensorCartanInclusion b X
    have hZ : (Z : g) = 1 ⊗ₜ[ℝ] (X : Lhat) := realTensorCartanInclusion_coe b X
    change χ Z - ρC Z = ν x
    rw [hχ X Z hZ, hρ X Z hZ, LinearMap.add_apply, add_sub_cancel_right]
    exact congrArg ν (eA.apply_symm_apply x)
  intro pHC hpHC ν ν' χ χ' hχ hχ'
  obtain ⟨_, _, _, _, _, heval⟩ := opposite_harishChandra_surjective h HC hregC pHC hpHC
  have horbit := complexifiedCartanWeylOrbit_iff_originalParameterWeylOrbit r a eA c hcoords
    (χ.toLinearMap - ρC) (χ'.toLinearMap - ρC)
  change (∃ w : Q.weylGroup, χ.toLinearMap - ρC =
      RootPairing.Equiv.weightHom Q w.1 (χ'.toLinearMap - ρC)) ↔
    (∃ w : P.weylGroup, F (χ.toLinearMap - ρC) = w • F (χ'.toLinearMap - ρC)) at horbit
  rw [hparam ν χ hχ, hparam ν' χ' hχ'] at horbit
  exact (heval χ χ').trans horbit

end Langlands.RealCoveringGroups
