import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicCompactAction
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Smooth symmetric powers

The diagonal action on symmetric powers of a finite-dimensional smooth representation is smooth.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]

/-- The diagonal action induces the symmetric power representation.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_symmetricPower_representation (r : Representation ℂ K V) (n : ℕ) :
    ∃ R : Representation ℂ K (Sym[ℂ]^n V),
      ∀ t (x : Fin n → V), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (r t ∘ x) := by
  classical
  choose A hA using fun t : K ↦ (existsUnique_symmetricPower_map (r t) n).exists
  let R : Representation ℂ K (Sym[ℂ]^n V) :=
    { toFun := A
      map_one' := by
        apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
        intro x
        simp only [hA, map_one, Module.End.one_apply]
        rfl
      map_mul' := fun t s ↦ by
        apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) V)
        intro x
        simp only [Module.End.mul_apply, hA, map_mul]
        rfl }
  exact ⟨R, hA⟩

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace K] [ChartedSpace H K]

local instance symPowerReal : Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance symPowerRealTower : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance symPowerModuleReal (n : ℕ) : Module ℝ (Sym[ℂ]^n V) :=
  Module.restrictScalars ℝ ℂ (Sym[ℂ]^n V)
local instance symPowerScalarTower (n : ℕ) : IsScalarTower ℝ ℂ (Sym[ℂ]^n V) :=
  IsScalarTower.restrictScalars ℝ ℂ (Sym[ℂ]^n V)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A symmetric power of a smooth finite-dimensional representation is
smooth and finite dimensional.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem isSmoothFiniteRepresentation_symmetricPower
    (r : Representation ℂ K V) (n : ℕ) (hV : Module.Finite ℂ V)
    (hr : IsSmoothFiniteRepresentation (I := I) hV r)
    (R : Representation ℂ K (Sym[ℂ]^n V))
    (hR : ∀ t (x : Fin n → V), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (r t ∘ x)) :
    ∃ h : Module.Finite ℂ (Sym[ℂ]^n V), IsSmoothFiniteRepresentation (I := I) h R := by
  classical
  let := hV
  let h : Module.Finite ℂ (Sym[ℂ]^n V) := Module.Finite.of_surjective
    (SymmetricPower.mk ℂ (Fin n) V) (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin n) V))
  let := h
  let b := Module.finBasis ℂ V
  let e := (Module.finBasis ℂ (Sym[ℂ]^n V)).equivFun
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff⟩
  refine ⟨h, (isSmoothFiniteRepresentation_iff_contMDiff h R e).mpr ?_⟩
  intro z
  have hz : z ∈ Submodule.span ℂ (Set.range (SymmetricPower.tprod ℂ (ι := Fin n) (M := V))) := by
    rw [SymmetricPower.span_tprod_eq_top]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun z _ ↦ ContMDiff I 𝓘(ℝ, _) ∞ (fun t ↦ e (R t z)))
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, rfl⟩
    apply contMDiff_pi_space.mpr
    intro j
    let f : MultilinearMap ℂ (fun _ : Fin n ↦ V) ℂ :=
      ((LinearMap.proj j).comp e.toLinearMap).compMultilinearMap (SymmetricPower.tprod ℂ)
    have hformula : (fun t : K ↦ e (R t (SymmetricPower.tprod ℂ x)) j) =
        fun t ↦ ∑ a : Fin n → Fin (Module.finrank ℂ V),
          (∏ i, b.coord (a i) (r t (x i))) * f (b ∘ a) := by
      funext t
      rw [hR]
      change f (fun i ↦ r t (x i)) = _
      have he : (fun i ↦ r t (x i)) = fun i ↦ ∑ a, b.coord a (r t (x i)) • b a :=
        funext fun i ↦ (b.sum_repr (r t (x i))).symm
      rw [he, f.map_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact f.map_smul_univ _ _
    rw [hformula]
    apply contMDiff_finsetSum
    intro a _
    apply ContMDiff.mul _ contMDiff_const
    apply contMDiff_finsetProd
    intro i _
    exact contMDiff_linearMap_finite_orbit hV r hr (b.coord (a i)) (x i)
  · simpa only [map_zero] using (contMDiff_const : ContMDiff I 𝓘(ℝ, _) ∞ (fun _ : K ↦ e 0))
  · intro x y _ _ hx hy
    have he : (fun t : K ↦ e (R t (x + y))) =
        (fun t ↦ e (R t x)) + (fun t ↦ e (R t y)) := by
      funext t
      simp only [map_add, Pi.add_apply]
    rw [he]
    exact hx.add hy
  · intro c x _ hx
    have he : (fun t : K ↦ e (R t (c • x))) =
        (fun _ : K ↦ c) • (fun t ↦ e (R t x)) := by
      funext t
      simp only [map_smul]
      rfl
    rw [he]
    let A := Fin (Module.finrank ℂ (Sym[ℂ]^n V)) → ℂ
    let m : A →L[ℝ] A := ((LinearMap.lsmul ℂ A c).restrictScalars ℝ).toContinuousLinearMap
    exact m.contMDiff.comp hx

end Smooth

end Langlands.RealCoveringGroups
