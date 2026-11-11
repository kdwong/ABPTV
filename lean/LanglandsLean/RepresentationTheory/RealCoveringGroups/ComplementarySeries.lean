import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms

/-!
# Complementary series of distinguished constituents

The actions of the distinguished constituents are supplied for each parameter.
The comparison is the transpose of the real Cartan isomorphism, acting on
complex-valued real-linear functionals by precomposition.
-/

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A A' K K' L L' : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
  [Group K] [Group K'] [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
  {V : (A →ₗ[ℝ] ℂ) → Type*} {V' : (A' →ₗ[ℝ] ℂ) → Type*}
  [∀ ν, AddCommGroup (V ν)] [∀ ν, Module ℂ (V ν)]
  [∀ ν, Module ℝ (V ν)] [∀ ν, IsScalarTower ℝ ℂ (V ν)]
  [∀ η, AddCommGroup (V' η)] [∀ η, Module ℂ (V' η)]
  [∀ η, Module ℝ (V' η)] [∀ η, IsScalarTower ℝ ℂ (V' η)]

/-- The complementary series consists of the parameters at which the
specified distinguished constituent is unitarizable.

Blueprint: unitary_shimura.complementary_series_of_constituents
-/
def complementarySeries (ρ : ∀ ν, Representation ℂ K (V ν))
    (σ : ∀ ν, L →ₗ⁅ℝ⁆ Module.End ℂ (V ν)) : Set (A →ₗ[ℝ] ℂ) :=
  {ν | IsUnitarizable (ρ ν) (σ ν)}

/-- The assertion of the unitary Shimura correspondence for the specified
families of distinguished constituents and Cartan isomorphism.

Blueprint: unitary_shimura.complementary_series_of_constituents
-/
def UnitaryShimuraCorrespondence (D : A' ≃ₗ[ℝ] A)
    (ρ : ∀ ν, Representation ℂ K (V ν)) (σ : ∀ ν, L →ₗ⁅ℝ⁆ Module.End ℂ (V ν))
    (ρ' : ∀ η, Representation ℂ K' (V' η)) (σ' : ∀ η, L' →ₗ⁅ℝ⁆ Module.End ℂ (V' η)) :
    Prop :=
  ∀ ν, IsUnitarizable (ρ ν) (σ ν) ↔
    IsUnitarizable (ρ' (ν.comp D.toLinearMap)) (σ' (ν.comp D.toLinearMap))

/-- Pointwise equivalence of unitarizability is equivalent to bijectivity
of the parameter comparison on the two complementary series sets.

Blueprint: unitary_shimura.complementary_series_of_constituents
-/
theorem unitaryShimuraCorrespondence_iff_bijOn (D : A' ≃ₗ[ℝ] A)
    (ρ : ∀ ν, Representation ℂ K (V ν)) (σ : ∀ ν, L →ₗ⁅ℝ⁆ Module.End ℂ (V ν))
    (ρ' : ∀ η, Representation ℂ K' (V' η)) (σ' : ∀ η, L' →ₗ⁅ℝ⁆ Module.End ℂ (V' η)) :
    UnitaryShimuraCorrespondence D ρ σ ρ' σ' ↔
      Set.BijOn (fun ν : A →ₗ[ℝ] ℂ ↦ ν.comp D.toLinearMap)
        (complementarySeries ρ σ) (complementarySeries ρ' σ') := by
  let e := LinearEquiv.congrLeft ℂ ℂ D.symm
  change (∀ ν, ν ∈ complementarySeries ρ σ ↔ e ν ∈ complementarySeries ρ' σ') ↔
    Set.BijOn e (complementarySeries ρ σ) (complementarySeries ρ' σ')
  constructor
  · intro h
    refine ⟨fun ν hν ↦ (h ν).mp hν, e.injective.injOn, ?_⟩
    intro η hη
    refine ⟨e.symm η, (h (e.symm η)).mpr ?_, e.apply_symm_apply η⟩
    rwa [e.apply_symm_apply]
  · intro h ν
    refine ⟨fun hν ↦ h.mapsTo hν, fun hν ↦ ?_⟩
    obtain ⟨μ, hμ, he⟩ := h.surjOn hν
    rwa [e.injective he] at hμ

end Langlands.RealCoveringGroups
