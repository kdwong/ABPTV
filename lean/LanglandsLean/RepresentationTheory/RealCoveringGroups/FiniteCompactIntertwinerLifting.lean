import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation
import Mathlib.RepresentationTheory.Semisimple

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


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- A smooth finite-dimensional representation of a compact Hausdorff
group is semisimple. Averaging a section of the quotient by an invariant
subspace produces an invariant complement.

Blueprint: unitary_shimura.smooth_locally_finite_intertwiner_lifting
-/
theorem isSemisimpleRepresentation_of_smoothFinite
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    Representation.IsSemisimpleRepresentation ρ := by
  let := hV
  constructor
  intro P
  let S := P.toSubmodule
  let τ := ρ.quotient S (fun g _ hx ↦ P.apply_mem_toSubmodule g hx)
  let q : ρ.IntertwiningMap τ := ⟨S.mkQ, fun _ ↦ by ext; rfl⟩
  have hq : Function.Surjective q := S.mkQ_surjective
  have hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ (V ⧸ S)) τ := by
    let e := (Module.finBasis ℂ (V ⧸ S)).equivFun
    apply (isSmoothFiniteRepresentation_iff_contMDiff (I := I) inferInstance τ e).mpr
    intro x
    obtain ⟨v, rfl⟩ := hq x
    have h := contMDiff_linearMap_finite_orbit hV ρ hρ (e.toLinearMap.comp S.mkQ) v
    exact h.congr fun k ↦ congrArg e (q.isIntertwining ρ τ k v)
  obtain ⟨ℓ, hℓ⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  obtain ⟨j, hj⟩ := exists_intertwining_lift_of_smoothFinite hτ hρ q
    (Representation.IntertwiningMap.id τ) ℓ (fun x ↦ DFunLike.congr_fun hℓ x)
  have hsection (x : V ⧸ S) : q (j x) = x := hj x
  have hker : LinearMap.ker q.toLinearMap = S := S.ker_mkQ
  have hcomp : IsCompl S (LinearMap.range j.toLinearMap) := by
    constructor
    · rw [disjoint_iff_inf_le]
      intro v hv
      obtain ⟨x, hx⟩ := hv.2
      have hzero : q v = 0 := LinearMap.mem_ker.mp (hker.symm ▸ hv.1)
      have hxzero : x = 0 := by rw [← hsection x, show j x = v from hx, hzero]
      rw [← hx, hxzero, map_zero]
      exact Submodule.zero_mem ⊥
    · rw [codisjoint_iff_le_sup]
      intro v _
      have hv : v - j (q v) ∈ S := by
        have hz : q (v - j (q v)) = 0 := by rw [map_sub, hsection, sub_self]
        exact (SetLike.ext_iff.mp hker (v - j (q v))).mp (LinearMap.mem_ker.mpr hz)
      exact Submodule.mem_sup.mpr
        ⟨v - j (q v), hv, j (q v), ⟨q v, rfl⟩, sub_add_cancel _ _⟩
  refine ⟨j.range, ?_⟩
  constructor
  · exact disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hcomp.inf_eq_bot)
  · exact codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hcomp.sup_eq_top)

open scoped MonoidAlgebra

/-- Every smooth locally finite representation of a compact Hausdorff
group is semisimple.

Blueprint: unitary_shimura.smooth_locally_finite_semisimple
-/
theorem isSemisimpleRepresentation_of_smoothLocallyFinite
    {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (ρ : Representation ℂ K V) (hρ : IsSmoothLocallyFinite (I := I) ρ) :
    Representation.IsSemisimpleRepresentation ρ := by
  classical
  choose S hv hS hs using hρ
  let j (v : V) : (S v).toRepresentation.IntertwiningMap ρ :=
    ⟨(S v).toSubmodule.subtype, fun k ↦ by ext; rfl⟩
  let J (v : V) := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (j v)
  apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (p := fun v ↦ LinearMap.range (J v)) ?_ ?_
  · intro v
    let := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (isSemisimpleRepresentation_of_smoothFinite (hS v) (S v).toRepresentation
        (smoothFiniteRepresentation_change_realScalars (hS v) (S v).toRepresentation (hs v)))
    exact IsSemisimpleModule.range (J v)
  · apply top_unique
    intro x _
    let v := ρ.asModuleEquiv x
    exact Submodule.mem_iSup_of_mem v ⟨⟨v, hv v⟩, rfl⟩

end Langlands.RealCoveringGroups
