import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFinite

/-!
# Finite smooth subrepresentations containing finitely many vectors

A sum of two finite-dimensional smooth subrepresentations is again finite
dimensional and smooth. Thus in a smooth locally finite representation any
finite set of vectors lies in one finite-dimensional smooth subrepresentation.
No topology on the ambient representation is required.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- A linear map sends a smooth finite-dimensional orbit map to a smooth map. -/
theorem contMDiff_linearMap_finite_orbit
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (hW : Module.Finite ℂ W) (τ : Representation ℂ K W)
    (hτ : IsSmoothFiniteRepresentation (I := I) hW τ)
    (L : W →ₗ[ℂ] F) (w : W) :
    ContMDiff I 𝓘(ℝ, F) ∞ (fun k ↦ L (τ k w)) := by
  let := hW
  let F' := Fin (Module.finrank ℂ W) → ℂ
  let e : W ≃ₗ[ℂ] F' := (Module.finBasis ℂ W).equivFun
  let T : F' →L[ℝ] F := (L.comp e.symm.toLinearMap).restrictScalars ℝ
    |>.toContinuousLinearMap
  have he := (isSmoothFiniteRepresentation_iff_contMDiff hW τ e).mp hτ w
  have ht := T.contMDiff.comp he
  change ContMDiff I 𝓘(ℝ, F) ∞ (fun k ↦ L (e.symm (e (τ k w)))) at ht
  simpa only [LinearEquiv.symm_apply_apply] using ht

/-- A sum of two finite-dimensional smooth subrepresentations is a
finite-dimensional smooth subrepresentation.

Blueprint: unitary_shimura.finite_smooth_subrepresentation
-/
theorem isSmoothFiniteRepresentation_sup
    {ρ : Representation ℂ K V} (S T : Subrepresentation ρ)
    (hS : Module.Finite ℂ S.toSubmodule) (hT : Module.Finite ℂ T.toSubmodule)
    (hs : IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation)
    (ht : IsSmoothFiniteRepresentation (I := I) hT T.toRepresentation) :
    ∃ h : Module.Finite ℂ (S ⊔ T).toSubmodule,
      IsSmoothFiniteRepresentation (I := I) h (S ⊔ T).toRepresentation := by
  let := hS
  let := hT
  let U := S ⊔ T
  let hU : Module.Finite ℂ U.toSubmodule := by
    change Module.Finite ℂ ↑(S.toSubmodule ⊔ T.toSubmodule)
    infer_instance
  refine ⟨hU, ?_⟩
  let := hU
  let e : U.toSubmodule ≃ₗ[ℂ] (Fin (Module.finrank ℂ U.toSubmodule) → ℂ) :=
    (Module.finBasis ℂ U.toSubmodule).equivFun
  apply (isSmoothFiniteRepresentation_iff_contMDiff hU U.toRepresentation e).mpr
  intro w
  obtain ⟨v, hv, u, hu, heq⟩ := Submodule.mem_sup.mp w.property
  let iS : S.toSubmodule →ₗ[ℂ] U.toSubmodule := Submodule.inclusion le_sup_left
  let iT : T.toSubmodule →ₗ[ℂ] U.toSubmodule := Submodule.inclusion le_sup_right
  have h1 := contMDiff_linearMap_finite_orbit hS S.toRepresentation hs
    (e.toLinearMap.comp iS) ⟨v, hv⟩
  have h2 := contMDiff_linearMap_finite_orbit hT T.toRepresentation ht
    (e.toLinearMap.comp iT) ⟨u, hu⟩
  have he (k : K) :
      iS (S.toRepresentation k ⟨v, hv⟩) + iT (T.toRepresentation k ⟨u, hu⟩) =
        U.toRepresentation k w := by
    apply Subtype.ext
    change ρ k v + ρ k u = ρ k w.val
    rw [← map_add, heq]
  have h := h1.add h2
  change ContMDiff I 𝓘(ℝ, _) ∞ (fun k ↦
    e (iS (S.toRepresentation k ⟨v, hv⟩)) +
      e (iT (T.toRepresentation k ⟨u, hu⟩))) at h
  simpa only [← map_add, he] using h

/-- In a smooth locally finite representation every finite set lies in a
single finite-dimensional smooth subrepresentation.

Blueprint: unitary_shimura.finite_smooth_subrepresentation
-/
theorem IsSmoothLocallyFinite.exists_finite_subrepresentation_containing_finset
    {ρ : Representation ℂ K V} (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (s : Finset V) :
    ∃ S : Subrepresentation ρ, (∀ v ∈ s, v ∈ S) ∧
      ∃ hS : Module.Finite ℂ S.toSubmodule,
        IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨S, _, hS, hs⟩ := hρ 0
    exact ⟨S, by simp, hS, smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs⟩
  | insert v s _ ih =>
    obtain ⟨S, hvs, hS, hs⟩ := ih
    obtain ⟨T, hv, hT, ht⟩ := hρ v
    obtain ⟨hU, hsu⟩ := isSmoothFiniteRepresentation_sup S T hS hT hs
      (smoothFiniteRepresentation_change_realScalars hT T.toRepresentation ht)
    refine ⟨S ⊔ T, ?_, hU,
      smoothFiniteRepresentation_change_realScalars hU (S ⊔ T).toRepresentation hsu⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (show T.toSubmodule ≤ (S ⊔ T).toSubmodule from le_sup_right) hv
    · exact (show S.toSubmodule ≤ (S ⊔ T).toSubmodule from le_sup_left) (hvs w hw)

end Langlands.RealCoveringGroups
