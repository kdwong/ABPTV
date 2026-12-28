import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.DerivedCartanRootComparison
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootBaseRegularDirection
import Mathlib.Analysis.Complex.Basic

/-! # The positive derived base and extension of real Cartan parameters -/

noncomputable section
open LieAlgebra LieModule Langlands.RootData Module

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false in
/-- The positive roots and parameter coordinates of the original splitting
Cartan agree with those of its actual derived Cartan. -/
theorem exists_derivedCartan_positive_parameter
    {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L] [AddCommGroup A] [Module ℝ A]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0) (c₀ : a ≃ₗ[ℝ] A) :
    let D := derivedSeries ℝ L 1
    let aD := a.comap D.incl
    let : aD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
    let : IsTriangularizable ℝ aD D := isTriangularizable_comap_ideal a D
    let : IsKilling ℝ D := isKilling_derivedSeries
    ∃ (q : a.root ≃ aD.root) (b : (IsKilling.rootSystem aD).Base)
      (cA : aD →ₗ[ℝ] A),
      (∀ (α : a.root) (X : aD), (q α).1 X = α.1 ⟨X.1.1, X.2⟩) ∧
      (∀ α : a.root, b.IsPos (q α) ↔ 0 < α.1 H) ∧
      (∀ X : aD, cA X = c₀ ⟨X.1.1, X.2⟩) := by
  classical
  intro D aD _ _ _
  obtain ⟨q, hq⟩ := exists_rootEquiv_derivedCartan a
  obtain ⟨z, hz, d, hd, hH⟩ := exists_mem_center_add_mem_cartan_comap a D
    (center_sup_derived_toSubmodule (K := ℝ) (L := L)) H
  let HD : aD := ⟨d, hd⟩
  have heval (α : a.root) : (q α).1 HD = α.1 H := by
    rw [hq]
    let za : a := ⟨z, center_le_of_isCartanSubalgebra a hz⟩
    let da : a := ⟨(d : L), hd⟩
    have heq : H = za + da := Subtype.ext hH
    have hzα := root_apply_center_eq_zero a α za hz
    change α.1 da = α.1 H
    change (α.1 : a →ₗ[ℝ] ℝ) za = 0 at hzα
    change (α.1 : a →ₗ[ℝ] ℝ) da = (α.1 : a →ₗ[ℝ] ℝ) H
    rw [heq, map_add, hzα, zero_add]
  let P := IsKilling.rootSystem aD
  let f : Module.Dual ℝ (Module.Dual ℝ aD) := Module.Dual.eval ℝ aD HD
  have hf (β : aD.root) : f (P.root β) ≠ 0 := by
    obtain ⟨α, rfl⟩ := q.surjective β
    change (q α).1 HD ≠ 0
    rw [heval]
    exact hreg α
  obtain ⟨b, _, hb⟩ := exists_rootBase_of_regular_real_functional P f hf
  let j : aD →ₗ[ℝ] a :=
    { toFun := fun X ↦ ⟨X.1.1, X.2⟩
      map_add' := fun X Y ↦ rfl
      map_smul' := fun r X ↦ rfl }
  refine ⟨q, b, c₀.toLinearMap.comp j, hq, ?_, fun _ ↦ rfl⟩
  intro α
  exact (hb (q α)).trans (by change (0 < (q α).1 HD) ↔ _; rw [heval])

set_option backward.isDefEq.respectTransparency false in
/-- Every real derived Cartan parameter has a real extension in
the original full inducing coordinates with zero central part. -/
theorem exists_original_real_parameter_zero_center
    {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L] [AddCommGroup A] [Module ℝ A]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (c : a ≃ₗ[ℝ] A)
    (q : Dual ℝ (a.comap (derivedSeries ℝ L 1).incl)) :
    ∃ ν : A →ₗ[ℝ] ℂ,
      (∀ X, (ν X).im = 0) ∧
      (∀ X : a.comap (derivedSeries ℝ L 1).incl,
        ν (c ⟨X.1.1, X.2⟩) = (q X : ℂ)) ∧
      (∀ z : center ℝ L,
        ν (c ⟨z, center_le_of_isCartanSubalgebra a z.property⟩) = 0) := by
  let D := derivedSeries ℝ L 1
  let Z := (center ℝ L).toSubmodule
  let aD := a.comap D.incl
  have hDZ : IsCompl D.toSubmodule Z :=
    (LieSubmodule.isCompl_toSubmodule.mpr
      (isCompl_center_derivedSeries (K := ℝ) (L := L))).symm
  let p := D.toSubmodule.projectionOnto Z hDZ
  have hpZ (z : L) (hz : z ∈ center ℝ L) : p z = 0 :=
    (Submodule.projectionOnto_apply_eq_zero_iff hDZ).2 hz
  have hpD (d : D) : p (d : L) = d := Submodule.projectionOnto_apply_left hDZ d
  have hpa (H : a) : (p H : L) ∈ a := by
    obtain ⟨z, hz, d, hd, hH⟩ := exists_mem_center_add_mem_cartan_comap a D
      (center_sup_derived_toSubmodule (K := ℝ) (L := L)) H
    rw [hH, map_add, hpZ z hz, hpD d, zero_add]
    exact hd
  let π : a →ₗ[ℝ] aD :=
    { toFun := fun H ↦ ⟨p H, hpa H⟩
      map_add' := fun H H' ↦ Subtype.ext (p.map_add H H')
      map_smul' := fun r H ↦ Subtype.ext (p.map_smul r H) }
  have hπD (X : aD) : π ⟨X.1.1, X.2⟩ = X := Subtype.ext (hpD X.1)
  have hπZ (z : center ℝ L) :
      π ⟨z, center_le_of_isCartanSubalgebra a z.property⟩ = 0 :=
    Subtype.ext (hpZ z z.property)
  let ν : A →ₗ[ℝ] ℂ :=
    (Algebra.linearMap ℝ ℂ).comp (q.comp (π.comp c.symm.toLinearMap))
  have hνD (X : aD) : ν (c ⟨X.1.1, X.2⟩) = (q X : ℂ) := by
    change (q (π (c.symm (c ⟨X.1.1, X.2⟩))) : ℂ) = (q X : ℂ)
    rw [c.symm_apply_apply, hπD]
  have hνZ (z : center ℝ L) :
      ν (c ⟨z, center_le_of_isCartanSubalgebra a z.property⟩) = 0 := by
    change (q (π (c.symm (c ⟨z, center_le_of_isCartanSubalgebra a z.property⟩))) : ℂ) = 0
    rw [c.symm_apply_apply, hπZ, q.map_zero, Complex.ofReal_zero]
  exact ⟨ν, fun X ↦ Complex.ofReal_im (q (π (c.symm X))), hνD, hνZ⟩

end Langlands.RealCoveringGroups
