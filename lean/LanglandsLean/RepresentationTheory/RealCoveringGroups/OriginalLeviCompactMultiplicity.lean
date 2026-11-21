import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Compact multiplicity in the original Levi principal series -/

noncomputable section

open Representation
open scoped Manifold

namespace Langlands.RealCoveringGroups

local instance leviCompactMultiplicityModuleReal (V : Type*)
    [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance leviCompactMultiplicityScalarTower (V : Type*)
    [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
/-- The original compact inducing intersection is contained in the Levi.
Its irreducible inducing type consequently has compact multiplicity one
in the common compact realization for the Levi.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem finrank_originalLevi_compactType_common_realization
    {G V E : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B P L K : Subgroup G) (hBP : B ≤ P) (hPK : P ⊓ K ≤ L)
    [ChartedSpace E (K.comap L.subtype)]
    (κ : Representation ℂ K V)
    [IsIrreducible (κ.comp (B.comap K.subtype).subtype)]
    (hκ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E))
      (inferInstance : Module.Finite ℂ V) (κ.comp (L.subtype.subgroupComap K))) :
    let D := B.comap L.subtype
    let C := K.comap L.subtype
    let ρ : Representation ℂ C V := κ.comp (L.subtype.subgroupComap K)
    let i := (D.comap C.subtype).subtype
    Module.finrank ℂ (IntertwiningMap ρ
      (smoothLocallyFinitePart 𝓘(ℝ, E) (coind i (ρ.comp i))).toRepresentation) = 1 := by
  intro D C ρ i
  let q := L.subtype.subgroupComap K
  let u : (D.comap C.subtype) →* B.comap K.subtype :=
    (q.comp i).codRestrict _ (fun x ↦ x.property)
  have hu : Function.Surjective u := by
    intro x
    have hxL : (x.val : G) ∈ L := hPK ⟨hBP x.property, x.val.property⟩
    exact ⟨⟨⟨⟨x.val, hxL⟩, x.val.property⟩, x.property⟩, rfl⟩
  have hρ : ρ.comp i = (κ.comp (B.comap K.subtype).subtype).comp u := rfl
  let : IsIrreducible (ρ.comp i) := hρ.symm ▸
    (irreducible_comp_surjective_iff u hu _).mpr inferInstance
  rw [LinearEquiv.finrank_eq (smoothCompactCoinducedIntertwiningEquiv i ρ (ρ.comp i) inferInstance hκ)]
  exact IsIrreducible.finrank_intertwiningMap_self _

end Langlands.RealCoveringGroups
