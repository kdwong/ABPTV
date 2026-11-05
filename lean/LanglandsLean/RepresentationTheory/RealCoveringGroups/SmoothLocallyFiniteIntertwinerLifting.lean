import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation

/-!
# Exactness of compact-type multiplicity spaces

A linear lift of the finite-dimensional source has image in one finite
smooth invariant subspace. Averaging on this subspace proves surjectivity
on intertwining spaces, without a topology on the ambient modules.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

/-- Every intertwiner from a finite-dimensional smooth representation
lifts across a surjective intertwiner with smooth locally finite domain.

Blueprint: unitary_shimura.smooth_locally_finite_intertwiner_lifting
-/
theorem exists_intertwining_lift_of_smoothLocallyFinite
    {E H K U V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ K U} {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (q : ρ.IntertwiningMap σ) (hq : Function.Surjective q)
    (f : τ.IntertwiningMap σ) :
    ∃ a : τ.IntertwiningMap ρ, ∀ u, q (a u) = f u := by
  classical
  obtain ⟨r, hr⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  let ℓ : U →ₗ[ℂ] V := r.comp f.toLinearMap
  have hℓ (u : U) : q (ℓ u) = f u := DFunLike.congr_fun hr (f u)
  let b := Module.finBasis ℂ U
  let s : Finset V := Finset.univ.image (fun i ↦ ℓ (b i))
  obtain ⟨S, hs, hS, hSm⟩ := hρ.exists_finite_subrepresentation_containing_finset s
  let := hS
  have hmem (u : U) : ℓ u ∈ S.toSubmodule := by
    rw [← b.sum_repr u, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact S.toSubmodule.smul_mem _ (hs (ℓ (b i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  let ℓS : U →ₗ[ℂ] S.toSubmodule := ℓ.codRestrict S.toSubmodule hmem
  let iS : S.toRepresentation.IntertwiningMap ρ :=
    ⟨S.toSubmodule.subtype, by intro k; ext; rfl⟩
  let qS := q.comp iS
  let T := qS.range
  let : Module.Finite ℂ T.toSubmodule := Module.Finite.range qS.toLinearMap
  let q' : S.toRepresentation.IntertwiningMap T.toRepresentation :=
    ⟨qS.toLinearMap.codRestrict T.toSubmodule (fun v ↦ ⟨v, rfl⟩), fun k ↦ by
      ext v
      exact qS.isIntertwining _ _ k v⟩
  let f' : τ.IntertwiningMap T.toRepresentation :=
    ⟨f.toLinearMap.codRestrict T.toSubmodule (fun u ↦ ⟨ℓS u, hℓ u⟩), fun k ↦ by
      ext u
      exact f.isIntertwining τ σ k u⟩
  have hℓ' (u : U) : q' (ℓS u) = f' u := Subtype.ext (hℓ u)
  obtain ⟨a, ha⟩ := exists_intertwining_lift_of_smoothFinite hτ hSm q' f' ℓS hℓ'
  exact ⟨iS.comp a, fun u ↦ congrArg Subtype.val (ha u)⟩

end Langlands.RealCoveringGroups
