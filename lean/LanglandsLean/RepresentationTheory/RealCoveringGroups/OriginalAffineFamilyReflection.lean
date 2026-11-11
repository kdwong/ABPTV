import LanglandsLean.RepresentationTheory.RealCoveringGroups.PolynomialSphericalReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientSphericalCoefficientUnitarity
import Mathlib.Tactic

/-!
# Reflection on the original families through their compact restrictions

The original inducing carriers may vary with the parameter. Conjugating
the original odd-integral maps by their original compact equivalences
gives the actual maps on one fixed carrier. Polynomial reflection there
is pulled back to the original ambient coefficients and distinguished
unitarity predicates. All integral maps may fail to be invertible.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance affineFamilyReflectionRealModule (W : Type*) [AddCommGroup W]
    [Module ℂ W] : Module ℝ W := Module.restrictScalars ℝ ℂ W

local instance affineFamilyReflectionRealTower (W : Type*) [AddCommGroup W]
    [Module ℂ W] : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- Original compact equivalences, actual affine conjugate Lie actions
and original odd-integral Lie intertwiners imply equality of original
distinguished unitarity predicates at every pair of opposite parameters.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_family_reflection_unitarity_of_affine_compact_realization
    {E H K L U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [ChartedSpace H K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup U] [Module ℂ U]
    (V : ℂ → Type*) [∀ z, AddCommGroup (V z)] [∀ z, Module ℂ (V z)]
    (ρ : ∀ z, Representation ℂ K (V z))
    (d : ∀ z, (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ (V z))
    (ρ₀ : Representation ℂ K U) (e : ∀ z, Representation.Equiv (ρ z) ρ₀)
    (hρ : ∀ z, IsSmoothLocallyFinite (I := I) (ρ z))
    (hρ₀ : IsSmoothLocallyFinite (I := I) ρ₀)
    (hdim : Module.finrank ℂ ρ₀.invariants = 1)
    (v : ρ₀.invariants) (hv : v ≠ 0) (l : U →ₗ[ℂ] ℂ)
    (hl : l (v : U) = 1) (hlK : ∀ (k : K) (x : U), l (ρ₀ k x) = l x)
    (haffine : ∀ (z : ℂ) (X : ℂ ⊗[ℝ] L),
      (((e z).toLinearEquiv.lieConj.toLieHom).comp (d z)) X =
        (((e 0).toLinearEquiv.lieConj.toLieHom).comp (d 0)) X +
          z • ((((e 1).toLinearEquiv.lieConj.toLieHom).comp (d 1)) X -
            (((e 0).toLinearEquiv.lieConj.toLieHom).comp (d 0)) X))
    (T : ∀ n : ℕ, (ρ (2 * (n : ℂ) + 1)).IntertwiningMap
      (ρ (-(2 * (n : ℂ) + 1))))
    (hT : ∀ (n : ℕ) (X : ℂ ⊗[ℝ] L) (x : V (2 * (n : ℂ) + 1)),
      T n (d (2 * (n : ℂ) + 1) X x) =
        d (-(2 * (n : ℂ) + 1)) X (T n x))
    (c : ℕ → ℂ) (hc : ∀ n, c n ≠ 0)
    (hTv : ∀ n : ℕ,
      e (-(2 * (n : ℂ) + 1)) (T n ((e (2 * (n : ℂ) + 1)).symm (v : U))) =
        c n • (v : U)) :
    ∀ z : ℂ,
      IsUnitarizableDistinguishedConstituent (ρ z) (d z) (Representation.trivial ℂ K ℂ) ↔
        IsUnitarizableDistinguishedConstituent (ρ (-z)) (d (-z))
          (Representation.trivial ℂ K ℂ) := by
  classical
  let σ := fun z : ℂ ↦ ((e z).toLinearEquiv.lieConj.toLieHom).comp (d z)
  let T₀ : ℕ → ρ₀.IntertwiningMap ρ₀ := fun n ↦
    (e (-(2 * (n : ℂ) + 1))).toIntertwiningMap.comp
      ((T n).comp (e (2 * (n : ℂ) + 1)).symm.toIntertwiningMap)
  have hE (z : ℂ) (X : ℂ ⊗[ℝ] L) (x : V z) :
      e z (d z X x) = σ z X (e z x) := by
    change e z (d z X x) = e z (d z X ((e z).symm (e z x)))
    rw [(e z).symm_apply_apply]
  have hT₀ (n : ℕ) (X : ℂ ⊗[ℝ] L) (x : U) :
      T₀ n (σ (2 * (n : ℂ) + 1) X x) =
        σ (-(2 * (n : ℂ) + 1)) X (T₀ n x) := by
    change e (-(2 * (n : ℂ) + 1))
        (T n ((e (2 * (n : ℂ) + 1)).symm
          (e (2 * (n : ℂ) + 1)
            (d (2 * (n : ℂ) + 1) X ((e (2 * (n : ℂ) + 1)).symm x))))) = _
    rw [(e (2 * (n : ℂ) + 1)).symm_apply_apply, hT, hE]
    rfl
  have hcoeff :=
    spherical_coefficients_reflection_eq_of_affine_generators_and_integral_intertwiners
      ρ₀ σ (fun X ↦ σ 0 X) (fun X ↦ σ 1 X - σ 0 X)
      haffine hρ₀ hdim v hv l hl hlK T₀ c hc hTv hT₀
  let v₁ : ∀ z, (ρ z).invariants := fun z ↦
    ⟨(e z).symm (v : U), fun k ↦ by
      have h := (e z).symm.toIntertwiningMap.isIntertwining ρ₀ (ρ z) k (v : U)
      rw [v.property k] at h
      exact h.symm⟩
  let l₁ : ∀ z, V z →ₗ[ℂ] ℂ := fun z ↦ l.comp (e z).toLinearEquiv.toLinearMap
  have hv₁ (z : ℂ) : v₁ z ≠ 0 := by
    intro hz
    apply hv
    apply Subtype.ext
    have hz0 : (e z).symm (v : U) = (0 : V z) := congrArg Subtype.val hz
    have h := congrArg (e z) hz0
    change (v : U) = (0 : U)
    exact ((e z).apply_symm_apply (v : U)).symm.trans
      (h.trans (e z).toLinearEquiv.map_zero)
  have hl₁ (z : ℂ) : l₁ z (v₁ z : V z) = 1 := by
    change l (e z ((e z).symm (v : U))) = 1
    rw [(e z).apply_symm_apply, hl]
  have hK₁ (z : ℂ) (k : K) (x : V z) : l₁ z (ρ z k x) = l₁ z x := by
    change l (e z (ρ z k x)) = l (e z x)
    have he : e z (ρ z k x) = ρ₀ k (e z x) :=
      (e z).toIntertwiningMap.isIntertwining (ρ z) ρ₀ k x
    rw [he, hlK]
  have htransport (z : ℂ) :
      let q := FreeAlgebra.lift ℂ
        (Sum.elim (jointActionCompactHom (ρ z) (d z))
          (jointActionLieHom (ρ z) (d z)))
      let q₀ := FreeAlgebra.lift ℂ
        (Sum.elim (jointActionCompactHom ρ₀ (σ z)) (jointActionLieHom ρ₀ (σ z)))
      ∀ r : FreeAlgebra ℂ (K ⊕ (ℂ ⊗[ℝ] L)),
        l₁ z (q r • (v₁ z : V z)) = l (q₀ r • (v : U)) := by
    dsimp only
    intro r
    have h := freeAlgebra_intertwining_of_original_generators
      (ρ z) (d z) ρ₀ (σ z) (e z).toIntertwiningMap (hE z) r (v₁ z : V z)
    have heval : (e z).toIntertwiningMap (v₁ z : V z) = (v : U) :=
      (e z).apply_symm_apply (v : U)
    rw [heval] at h
    exact congrArg l h
  intro z
  apply isUnitarizableDistinguishedConstituent_iff_of_equal_ambient_coefficients
    (ρ z) (d z) (ρ (-z)) (d (-z)) (hρ z) (hρ (-z))
      ((finrank_invariants_of_equiv (e z)).trans hdim)
      ((finrank_invariants_of_equiv (e (-z))).trans hdim)
      (v₁ z) (v₁ (-z)) (hv₁ z) (hv₁ (-z))
      (l₁ z) (l₁ (-z)) (hl₁ z) (hl₁ (-z)) (hK₁ z) (hK₁ (-z))
  intro r
  exact (htransport z r).trans ((hcoeff z r).trans (htransport (-z) r).symm)

end Langlands.RealCoveringGroups
