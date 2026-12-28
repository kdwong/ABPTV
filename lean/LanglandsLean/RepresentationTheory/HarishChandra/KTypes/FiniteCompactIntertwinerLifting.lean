import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactOrbitFixedPoint
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSmoothSubrepresentation
import Mathlib.Analysis.Matrix.Normed
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SemisimpleMultiplicity

/-!
# Equivariant lifting on finite-dimensional smooth subrepresentations

The closed convex hull of the orbit of a linear lift under conjugation
consists of lifts. A fixed point in that hull is an equivariant lift.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open Matrix in
/-- A lift between finite-dimensional smooth representations of a compact
group can be chosen equivariantly.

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
  let b := Module.finBasis ℂ U
  let c := Module.finBasis ℂ V
  let d := Module.finBasis ℂ W
  let R := (LinearMap.toMatrixAlgEquiv c).toMonoidHom.comp ρ
  let S := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp τ
  have hR : Continuous R := continuous_matrix fun i j ↦ by
    change Continuous fun k ↦ LinearMap.toMatrix c c (ρ k) i j
    simp only [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply]
    exact (continuous_apply i).comp ((isSmoothFiniteRepresentation_iff_contMDiff _ ρ
      c.equivFun).mp hρ (c j)).continuous
  have hS : Continuous S := continuous_matrix fun i j ↦ by
    change Continuous fun k ↦ LinearMap.toMatrix b b (τ k) i j
    simp only [LinearMap.toMatrix_apply, ← Module.Basis.equivFun_apply]
    exact (continuous_apply i).comp ((isSmoothFiniteRepresentation_iff_contMDiff _ τ
      b.equivFun).mp hτ (b j)).continuous
  let N := Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ U)) ℂ
  let T (k : K) : N →ₗ[ℝ] N := {
    toFun := fun A ↦ R k * A * S k⁻¹
    map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun a A ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hT (k A) : T k A = R k * A * S k⁻¹ := rfl
  obtain ⟨B, hB, hfix⟩ := exists_fixed_in_closedConvexHull T
    (fun A ↦ by rw [hT, inv_one, map_one, map_one, Matrix.one_mul, Matrix.mul_one])
    (fun k l A ↦ by
      rw [hT, hT, hT, map_mul, _root_.mul_inv_rev, map_mul]
      repeat rw [Matrix.mul_assoc])
    (fun A ↦ (hR.matrix_mul continuous_const).matrix_mul (hS.comp continuous_inv))
    (LinearMap.toMatrix b c ℓ)
  let Q := LinearMap.toMatrix c d q.toLinearMap
  let F := LinearMap.toMatrix b d f.toLinearMap
  have hQ : Q * B = F := by
    apply closedConvexHull_min (t := {A : N | Q * A = F}) ?_ ?_
      (isClosed_eq (continuous_const.matrix_mul continuous_id) continuous_const) hB
    · rintro _ ⟨k, rfl⟩
      change Q * (R k * LinearMap.toMatrix b c ℓ * S k⁻¹) = F
      have hq := congrArg (LinearMap.toMatrix c d) (q.isIntertwining' k)
      have hf := congrArg (LinearMap.toMatrix b d) (f.isIntertwining' k)
      rw [LinearMap.toMatrix_comp c c d, LinearMap.toMatrix_comp c d d] at hq
      rw [LinearMap.toMatrix_comp b b d, LinearMap.toMatrix_comp b d d] at hf
      have he : Q * LinearMap.toMatrix b c ℓ = F := by
        unfold Q F
        rw [← LinearMap.toMatrix_comp, show q.toLinearMap.comp ℓ =
          f.toLinearMap from LinearMap.ext hℓ]
      change Q * R k = _ * Q at hq
      change F * S k = _ * F at hf
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hq, Matrix.mul_assoc _ Q, he, ← hf,
        Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    · intro A hA B hB a b _ _ hab
      change Q * A = F at hA
      change Q * B = F at hB
      change Q * (a • A + b • B) = F
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hA, hB, ← add_smul, hab, one_smul]
  obtain ⟨a, rfl⟩ := (LinearMap.toMatrix b c).surjective B
  refine ⟨⟨a, fun k ↦ ?_⟩, fun u ↦ ?_⟩
  · apply (LinearMap.toMatrix b c).injective
    rw [LinearMap.toMatrix_comp b b c, LinearMap.toMatrix_comp b c c]
    have h := congrArg (fun A : N ↦ A * S k) (hfix k).symm
    rw [hT, Matrix.mul_assoc _ (S k⁻¹), ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one] at h
    exact h
  · have h : q.toLinearMap.comp a = f.toLinearMap :=
      (LinearMap.toMatrix b d).injective ((LinearMap.toMatrix_comp b c d _ _).trans hQ)
    exact LinearMap.congr_fun h u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- A smooth finite-dimensional representation of a compact Hausdorff
group is semisimple. An equivariant section of the quotient by an invariant
subspace gives an invariant complement.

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
  apply semisimple_of_subrepresentations
  intro v
  obtain ⟨S, hv, hS, hs⟩ := hρ v
  exact ⟨S, hv, isSemisimpleRepresentation_of_smoothFinite hS S.toRepresentation
    (smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs)⟩

end Langlands.RealCoveringGroups
