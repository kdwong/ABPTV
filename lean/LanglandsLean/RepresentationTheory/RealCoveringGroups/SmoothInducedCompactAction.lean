import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Smoothness of the compact action on induced functions

On a finite-dimensional subspace of functions, scalar evaluations span the
dual. Smoothness of the orbit in each scalar evaluation therefore implies
smoothness of the orbit in the finite-dimensional subspace.
-/

noncomputable section

open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

variable {EG HG EK HK G K B V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK)
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  [Monoid B] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
  (i : K →* G) (φ : B →* G) (σ : Representation ℂ B V)

local notation "F" => smoothFiniteCoinducedSubrepresentation IG i φ σ

omit [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [Group K] in
private theorem contMDiff_basisCoordinates_of_eval
    {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (J : U →ₗ[ℂ] (G → V)) (hJ : Function.Injective J) (a : K → U)
    (ha : ∀ x : G, ContMDiff IK 𝓘(ℝ, V) ∞ (fun k ↦ J (a k) x)) :
    ContMDiff IK 𝓘(ℝ, Fin (Module.finrank ℂ U) → ℂ) ∞
      (fun k ↦ (Module.finBasis ℂ U).equivFun (a k)) := by
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let b := Module.finBasis ℂ V
  let L (p : G × Fin (Module.finrank ℂ V)) : U →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ b.repr (J w p.1) p.2
      map_add' := by intro w w'; simp
      map_smul' := by intro c w; simp }
  have hker : (⨅ p, LinearMap.ker (L p)) ≤ ⊥ := by
    intro w hw
    rw [Submodule.mem_bot]
    apply hJ
    funext x
    apply b.repr.injective
    ext j
    exact ((Submodule.mem_iInf _).mp hw (x, j) : L (x, j) w = 0).trans
      (by simp)
  apply contMDiff_pi_space.mpr
  intro j
  let ℓ : U →ₗ[ℂ] ℂ := (Module.finBasis ℂ U).coord j
  change ContMDiff IK 𝓘(ℝ, ℂ) ∞ (fun k ↦ ℓ (a k))
  have hℓ : ℓ ∈ Submodule.span ℂ (Set.range L) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker (hker.trans bot_le)
  refine Submodule.span_induction (p := fun m _ ↦
    ContMDiff IK 𝓘(ℝ, ℂ) ∞ (fun k ↦ m (a k)))
    ?_ ?_ ?_ ?_ hℓ
  · rintro _ ⟨⟨x, j⟩, rfl⟩
    let c := ((b.coord j).restrictScalars ℝ).toContinuousLinearMap
    exact c.contMDiff.comp (ha x)
  · exact contMDiff_const
  · exact fun _ _ _ _ hm hn ↦ hm.add hn
  · intro c m _ hm
    let C : ℂ →L[ℝ] ℂ :=
      ((c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ).toContinuousLinearMap
    exact C.contMDiff.comp hm

/-- The compact-finite smooth induced functions form a smooth locally finite
representation under restriction along the smooth compact group map.

Blueprint: unitary_shimura.smooth_induced_compact_action
-/
theorem isSmoothLocallyFinite_smoothFiniteCoinduced (hi : ContMDiff IK IG ∞ i) :
    IsSmoothLocallyFinite (I := IK) (K := K) (V := (F).toSubmodule) (F).toRepresentation := by
  intro f
  obtain ⟨T, hf, hT⟩ := f.property.2
  let S : Subrepresentation (F).toRepresentation :=
    ⟨T.toSubmodule.comap (F).toSubmodule.subtype,
      fun k w hw ↦ T.apply_mem_toSubmodule k hw⟩
  let j : S.toSubmodule →ₗ[ℂ] T.toSubmodule :=
    ((F).toSubmodule.subtype.comp S.toSubmodule.subtype).codRestrict
      T.toSubmodule Subtype.property
  have hj : Function.Injective j := by
    intro w w' h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : T.toSubmodule ↦ u.val) h
  let : AddCommGroup S.toSubmodule :=
    Submodule.addCommGroup (R := ℂ) (M := (F).toSubmodule) S.toSubmodule
  let : FiniteDimensional ℂ T.toSubmodule := hT
  have hS : Module.Finite ℂ S.toSubmodule :=
    FiniteDimensional.of_injective (K := ℂ) (V := S.toSubmodule) (V₂ := T.toSubmodule) j hj
  refine ⟨S, hf, hS, ?_⟩
  let := hS
  apply smoothFiniteRepresentation_change_realScalars (m₁ := S.toSubmodule.module')
    hS S.toRepresentation
  apply (isSmoothFiniteRepresentation_iff_contMDiff hS S.toRepresentation
    (Module.finBasis ℂ S.toSubmodule).equivFun).mpr
  intro w
  let J := (Representation.coindV φ σ).subtype.comp
    ((F).toSubmodule.subtype.comp S.toSubmodule.subtype)
  refine contMDiff_basisCoordinates_of_eval IK J
    (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)) _ ?_
  intro x
  exact w.val.property.1.comp (contMDiff_const.mul hi)

end Langlands.RealCoveringGroups
