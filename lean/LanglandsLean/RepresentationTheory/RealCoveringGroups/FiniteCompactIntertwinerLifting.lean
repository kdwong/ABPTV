import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite

/-!
# Equivariant lifting on finite-dimensional smooth subrepresentations

Haar averaging of a linear lift is applied after finite-dimensional linear
identification with normed coordinate spaces. The conclusion retains the
original vector spaces and intertwining maps.
-/

noncomputable section

open scoped Manifold ContDiff ContRepresentation

namespace Langlands.RealCoveringGroups

section Coordinates

variable {K X Y F P : Type*} [Group K]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Module.Finite ℂ F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [Module.Finite ℂ P]

private def continuousCoordinateRepresentation (ρ : Representation ℂ K X) (e : X ≃ₗ[ℂ] F) :
    ContRepresentation ℂ K F :=
  .ofMonoidHom
    { toFun := fun k ↦ LinearMap.toContinuousLinearMap ((e.conjAlgEquiv ℂ) (ρ k))
      map_one' := by
        ext v
        change e (ρ 1 (e.symm v)) = v
        simp
      map_mul' := fun k l ↦ by
        ext v
        change e (ρ (k * l) (e.symm v)) = e (ρ k (e.symm (e (ρ l (e.symm v)))))
        rw [e.symm_apply_apply, map_mul, Module.End.mul_apply] }

private def continuousCoordinateIntertwiner
    {ρ : Representation ℂ K X} {σ : Representation ℂ K Y}
    (e : X ≃ₗ[ℂ] F) (d : Y ≃ₗ[ℂ] P) (q : ρ.IntertwiningMap σ) :
    continuousCoordinateRepresentation ρ e →ⁱL continuousCoordinateRepresentation σ d where
  toContinuousLinearMap :=
    (d.toLinearMap.comp (q.toLinearMap.comp e.symm.toLinearMap)).toContinuousLinearMap
  isIntertwining' k := by
    ext v
    change d (q (e.symm (e (ρ k (e.symm v))))) =
      d (σ k (d.symm (d (q (e.symm v)))))
    rw [e.symm_apply_apply, d.symm_apply_apply, q.isIntertwining ρ σ k]

end Coordinates

/-- Haar averaging gives an equivariant lift whenever the source of the
given map and the space containing the lift are finite-dimensional smooth
representations of the compact group.

Blueprint: unitary_shimura.smooth_locally_finite_intertwiner_lifting
-/
theorem exists_intertwining_lift_of_smoothFinite
    {E H K U V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {τ : Representation ℂ K U} {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ V) ρ)
    (q : ρ.IntertwiningMap σ) (f : τ.IntertwiningMap σ)
    (ℓ : U →ₗ[ℂ] V) (hℓ : ∀ u, q (ℓ u) = f u) :
    ∃ a : τ.IntertwiningMap ρ, ∀ u, q (a u) = f u := by
  let eU := (Module.finBasis ℂ U).equivFun
  let eV := (Module.finBasis ℂ V).equivFun
  let eW := (Module.finBasis ℂ W).equivFun
  let τ' := continuousCoordinateRepresentation τ eU
  let ρ' := continuousCoordinateRepresentation ρ eV
  let σ' := continuousCoordinateRepresentation σ eW
  let q' := continuousCoordinateIntertwiner eV eW q
  let f' := continuousCoordinateIntertwiner eU eW f
  let ℓ' := (eV.toLinearMap.comp (ℓ.comp eU.symm.toLinearMap)).toContinuousLinearMap
  have hτ' : Continuous τ' := by
    apply continuous_clm_apply.mpr
    intro u
    exact ((isSmoothFiniteRepresentation_iff_contMDiff _ τ eU).mp hτ (eU.symm u)).continuous
  have hρ' : Continuous ρ' := by
    apply continuous_clm_apply.mpr
    intro v
    exact ((isSmoothFiniteRepresentation_iff_contMDiff _ ρ eV).mp hρ (eV.symm v)).continuous
  have hℓ' (u) : q' (ℓ' u) = f' u := by
    change eW (q (eV.symm (eV (ℓ (eU.symm u))))) = eW (f (eU.symm u))
    rw [eV.symm_apply_apply, hℓ]
  obtain ⟨a', ha'⟩ := exists_intertwining_lift_of_compact τ' ρ' σ' hτ' hρ' q' f' ℓ' hℓ'
  let a : τ.IntertwiningMap ρ :=
    ⟨eV.symm.toLinearMap.comp (a'.toContinuousLinearMap.toLinearMap.comp eU.toLinearMap), fun k ↦ by
      ext u
      apply eV.injective
      change eV (eV.symm (a' (eU (τ k u)))) = eV (ρ k (eV.symm (a' (eU u))))
      rw [eV.apply_symm_apply]
      have h := a'.isIntertwining k (eU u)
      change a' (eU (τ k (eU.symm (eU u)))) = eV (ρ k (eV.symm (a' (eU u)))) at h
      simpa only [eU.symm_apply_apply] using h⟩
  refine ⟨a, fun u ↦ eW.injective ?_⟩
  change eW (q (eV.symm (a' (eU u)))) = eW (f u)
  have h := ha' (eU u)
  change eW (q (eV.symm (a' (eU u)))) = eW (f (eU.symm (eU u))) at h
  simpa only [eU.symm_apply_apply] using h

end Langlands.RealCoveringGroups
