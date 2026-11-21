import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormEquivalence

/-!
# Real unitarity of distinguished restriction with canonical target actions

The quotient comparison is used on original source and target quotients.
Finite-index unitarity and the surjective real Lie homomorphism identify their
literal invariant-form conditions. Both distinguished constituents are
assumed to exist, and the assertion concerns their original actions.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K K' L L' V W U : Type*} [Group K] [Group K']
  [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
  (H : Subgroup K) [H.FiniteIndex]
  (π : Representation ℂ K' W) (τ : (ℂ ⊗[ℝ] L') →ₗ⁅ℂ⁆ Module.End ℂ W)
  (μ : Representation ℂ K U)

local instance distinguishedRealComparisonModule
    (Z : Type*) [AddCommGroup Z] [Module ℂ Z] : Module ℝ Z :=
  Module.restrictScalars ℝ ℂ Z
local instance distinguishedRealComparisonTower
    (Z : Type*) [AddCommGroup Z] [Module ℂ Z] : IsScalarTower ℝ ℂ Z :=
  IsScalarTower.restrictScalars ℝ ℂ Z
local instance distinguishedRealComparisonSourceAddCommGroup
    (Q : Submodule (jointActionAlgebra ρ d) V) : AddCommGroup Q :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ d) Q
local instance distinguishedRealComparisonTargetAddCommGroup
    (Q : Submodule (jointActionAlgebra π τ) W) : AddCommGroup Q :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) Q

local notation "A" => jointActionAlgebra ρ d
local notation "B" => jointActionAlgebra π τ
local notation "κ" => jointActionCompactHom ρ d
local notation "κ'" => jointActionCompactHom π τ

set_option maxHeartbeats 2400000 in
/-- A distinguished comparison through a surjective real Lie homomorphism and its
actual complexification preserves the original unitarity conditions.
The compact pullback is surjective, and the source restriction has finite index.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_surjective_real_restriction_comparison
    (q : H →* K') (hq : Function.Surjective q)
    (r : L →ₗ⁅ℝ⁆ L') (hr : Function.Surjective r)
    (c : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L'))
    (hc : ∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (hD : HasDistinguishedJointTypeSubquotient μ ρ d)
    (hD₀ : HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K' ℂ) π τ)
    (hcomp : HasDistinguishedSubquotientRestrictionComparison
      ρ d H π τ q c μ) :
    IsUnitarizableDistinguishedConstituent ρ d μ ↔
      IsUnitarizableDistinguishedConstituent π τ (Representation.trivial ℂ K' ℂ) := by
  have hDcopy := hD
  obtain ⟨S, T, hS, hmult, _⟩ := hDcopy
  let F := μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T))
  have hF : Module.finrank ℂ F = 1 := hmult
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hF]; decide)
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  have hD₀copy := hD₀
  obtain ⟨P, N, hP, hmult₀, _⟩ := hD₀copy
  let μ₀ := Representation.trivial ℂ K' ℂ
  let F₀ := μ₀.IntertwiningMap (algebraActionRepresentation κ' (P ⧸ N))
  have hF₀ : Module.finrank ℂ F₀ = 1 := hmult₀
  let : Nontrivial F₀ := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hF₀]; decide)
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : F₀)
  have hf₀one : f₀ (1 : ℂ) ≠ 0 := by
    intro hz
    apply hf₀
    apply DFunLike.ext
    intro z
    change f₀ z = 0
    have hz' := f₀.toLinearMap.map_smul z (1 : ℂ)
    change f₀ (z * 1) = z • f₀ 1 at hz'
    simpa only [mul_one, hz, smul_zero] using hz'
  let w : Representation.invariants (algebraActionRepresentation κ' (P ⧸ N)) :=
    ⟨f₀ 1, fun k ↦ by
      have hk := f₀.isIntertwining μ₀ _ k (1 : ℂ)
      simpa only [μ₀, Representation.trivial_apply, Module.End.one_apply] using hk.symm⟩
  have hw : w ≠ 0 := fun hz ↦ hf₀one (congrArg Subtype.val hz)
  obtain ⟨e, he⟩ := hcomp S T hS f hf P N hP w hw
  let dS := jointActionModuleLieHom ρ d (S ⧸ T)
  let dP := jointActionModuleLieHom π τ (P ⧸ N)
  have heR (X : L) (v : S ⧸ T) :
      e (realLieAction dS X v) =
        ((realLieAction dP).comp r) X (e v) := by
    change e (dS (1 ⊗ₜ[ℝ] X) v) = dP (1 ⊗ₜ[ℝ] r X) (e v)
    rw [← hc]
    exact he (1 ⊗ₜ[ℝ] X) v
  let : IsSimpleModule A (S ⧸ T) := hS
  have hsource := isUnitarizableDistinguishedConstituent_iff ρ d μ hD S T hS f hf
  have hrestrict := isUnitarizableJointAction_iff_comp_finiteIndex
    (Q := S ⧸ T) ρ d H adj hcov
  have hequiv := isUnitarizable_iff_of_intertwining_equiv e heR
  have hgroup := isUnitarizable_comp_iff_of_surjective q hq
    (algebraActionRepresentation κ' (P ⧸ N)) ((realLieAction dP).comp r)
  have hreal := isUnitarizable_comp_lieHom_iff_of_surjective r hr
    (algebraActionRepresentation κ' (P ⧸ N)) (realLieAction dP)
  have htarget := isUnitarizableDistinguishedConstituent_iff π τ μ₀ hD₀ P N hP f₀ hf₀
  exact hsource.trans (hrestrict.trans (hequiv.trans (hgroup.trans (hreal.trans htarget.symm))))

set_option maxHeartbeats 2400000 in
/-- A distinguished comparison through a real Lie isomorphism and its
complexification preserves the original unitarizability conditions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_real_restriction_comparison
    (q : H →* K') (hq : Function.Surjective q)
    (r : L' ≃ₗ⁅ℝ⁆ L)
    (c : (ℂ ⊗[ℝ] L') ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hc : ∀ z X, c (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] r X)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (hD : HasDistinguishedJointTypeSubquotient μ ρ d)
    (hD₀ : HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K' ℂ) π τ)
    (hcomp : HasDistinguishedSubquotientRestrictionComparison
      ρ d H π τ q c.symm.toLieHom μ) :
    IsUnitarizableDistinguishedConstituent ρ d μ ↔
      IsUnitarizableDistinguishedConstituent π τ (Representation.trivial ℂ K' ℂ) := by
  apply isUnitarizableDistinguishedConstituent_iff_of_surjective_real_restriction_comparison
    ρ d H π τ μ q hq r.symm.toLieHom r.symm.surjective c.symm.toLieHom _ adj hcov hD hD₀ hcomp
  intro z X
  apply c.injective
  change c (c.symm (z ⊗ₜ[ℝ] X)) = c (z ⊗ₜ[ℝ] r.symm X)
  rw [c.apply_symm_apply, hc, r.apply_symm_apply]

end Langlands.RealCoveringGroups
