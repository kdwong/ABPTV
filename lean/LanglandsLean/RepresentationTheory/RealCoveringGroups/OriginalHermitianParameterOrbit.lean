import LanglandsLean.RepresentationTheory.RealCoveringGroups.AdjointNormalizedInfinitesimalCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedParameterOrbit

/-! # The Weyl orbit of the negative conjugate in the original inducing coordinates -/

noncomputable section

open LieAlgebra LieModule UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Lhat L A K V : Type*} [LieRing Lhat] [LieAlgebra ℝ Lhat] [FiniteDimensional ℝ Lhat]
  [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  [AddCommGroup A] [Module ℝ A] [Group K] [AddCommGroup V] [Module ℂ V]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [Nontrivial V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A unitarizable module with the original normalized infinitesimal
character and compact Weyl symmetries has its parameter in the
original Weyl orbit of its negative conjugate.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem original_normalizedParameter_mem_weylOrbit_negConj_of_unitarizable
    (r : Lhat ≃ₗ⁅ℝ⁆ L) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (Hhat : a.comap r.toLieHom) (hH : r (Hhat : Lhat) = (H : L))
    (eA : a.comap r.toLieHom ≃ₗ[ℝ] A) (c : A ≃ₗ[ℝ] a)
    (hcoords : ∀ X : a.comap r.toLieHom, (c (eA X) : L) = r (X : Lhat))
    (HC : complexifiedLieSubalgebra (a.comap r.toLieHom))
    (hHC : (HC : ℂ ⊗[ℝ] Lhat) = 1 ⊗ₜ[ℝ] (Hhat : Lhat))
    (ρV : Representation ℂ K V) (d : (ℂ ⊗[ℝ] Lhat) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hU : IsUnitarizable ρV (realLieAction d)) (ν : A →ₗ[ℝ] ℂ) :
    let b := a.comap r.toLieHom
    let h := complexifiedLieSubalgebra b
    let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
    let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℝ Lhat := r.symm.isKilling
    let g := ℂ ⊗[ℝ] Lhat
    let : IsKilling ℂ g := isKilling_complexification
    let U := UniversalEnvelopingAlgebra ℂ g
    let Z := Subalgebra.center ℂ U
    let roots := (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.toLinearMap)
    let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
    let Q := IsKilling.rootSystem h
    let P := IsKilling.rootSystem a
    let : MulAction P.weylGroup (A →ₗ[ℝ] ℂ) := originalComplexInducingParameterAction a c.symm
    ∀ (p : Z →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h),
      (∀ z : Z, (z : U) - TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (p z) ∈
        Submodule.span ℂ {u : U | ∃ (X : positiveRootSubalgebra h HC) (v : U),
          u = ι ℂ (X : g) * v}) →
      ∀ (ξ : h →ₗ⁅ℂ⁆ ℂ),
        (∀ (X : b) (Y : h), (Y : g) = 1 ⊗ₜ[ℝ] (X : Lhat) → ξ Y = (ν + ρ) (eA X)) →
        HasInfinitesimalCharacter d ((UniversalEnvelopingAlgebra.lift ℂ ξ).comp p) →
        (∀ w : Q.weylGroup, ∃ (f : g ≃ₗ⁅ℂ⁆ g) (T : V ≃ₗ[ℂ] V),
          (∀ X : h, f (X : g) = (RootPairing.Equiv.coweightEquiv Q Q w.1 X : g)) ∧
          (∀ X v, T (d X v) = d (f X) (T v))) →
        ∃ w : P.weylGroup, ν = w • (-(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)) := by
  intro b h hCartanReal hCartanComplex hKillingReal g hKillingComplex U Z roots ρ Q P wAction
    p hp ξ hξ hχ hrep
  let : IsTriangularizable ℝ b Lhat := isTriangularizable_comap_lieEquiv r a
  let ν' : A →ₗ[ℝ] ℂ := -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)
  let ρC : Module.Dual ℂ h := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : h.root ↦ 0 < (α.1 HC).re), Q.root α
  have hρ (X : b) (Y : h) (hY : (Y : g) = 1 ⊗ₜ[ℝ] (X : Lhat)) : ρC Y = ρ (eA X) :=
    intrinsic_halfSum_eq_normalized_halfSum_on_real_cartan r a H Hhat hH eA c hcoords HC hHC X Y hY
  have hρreal (x : A) : conj (ρ x) = ρ x := by
    change conj ((1 / 2 : ℝ) • ((∑ α ∈ roots, α) x : ℂ)) =
      (1 / 2 : ℝ) • ((∑ α ∈ roots, α) x : ℂ)
    rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.conj_ofReal]
  obtain ⟨η, hη, _⟩ := existsUnique_complexified_cartan_character b
    ((ν' + ρ).comp eA.toLinearMap)
  have hη' (X : b) (Y : h) (hY : (Y : g) = 1 ⊗ₜ[ℝ] (X : Lhat)) :
      η Y = (ν' + ρ) (eA X) := hη X Y hY
  have hadj (X : b) (Y : h) (hY : (Y : g) = 1 ⊗ₜ[ℝ] (X : Lhat)) :
      η Y = -conj (ξ Y) + ρC Y + ρC Y := by
    rw [hη' X Y hY, hξ X Y hY, hρ X Y hY]
    change -conj (ν (eA X)) + ρ (eA X) =
      -conj (ν (eA X) + ρ (eA X)) + ρ (eA X) + ρ (eA X)
    rw [map_add, hρreal]
    abel
  have hregHat := regular_comap_lieEquiv r a H Hhat hH hreg
  have he := normalizedInfinitesimalCharacter_eq_negConj_of_unitarizable b Hhat hregHat
    HC hHC p hp ρV d hU ξ η hχ hrep hadj
  exact (original_normalized_infinitesimalCharacters_eq_iff_weylOrbit r a H hreg Hhat hH eA c
    hcoords HC hHC p hp ν ν' ξ η hξ hη').mp he

end Langlands.RealCoveringGroups
