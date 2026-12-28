import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularOperator
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CoefficientAverage

/-! # The transpose action on regular averages -/

open Langlands.RealCoveringGroups

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {R J : Type*} [CommRing R] [Algebra ℂ R] [Fintype J]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {m : Dual ℂ R} {D : J → Derivation ℂ R R}
    (hm : ∀ j f, m (D j f) = 0)

include hm

/-- Integration by parts for a first-order operator with regular coefficients.

Blueprint: harish_chandra.average_transpose
-/
theorem regular_transpose (b : R) (c : J → R) (h f : R) :
    m (h * regularOperator b (regularField D c) f) =
      m ((b*h - ∑ j, D j (c j*h)) * f) := by
  change m (h * (b*f+regularField D c f)) = _
  rw [regularField_apply,mul_add,Finset.mul_sum,sub_mul,Finset.sum_mul,
    map_add,map_sub,map_sum,map_sum,mul_left_comm h b f,← mul_assoc b h f,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he := hm j (c j * h * f)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,mul_comm f] at he
  rw [← mul_assoc,mul_comm h]
  exact eq_neg_of_add_eq_zero_left he

/-- The test functions are stable under transpose.

Blueprint: harish_chandra.average_transpose
-/
theorem average_transpose {F : V →ₗ[ℂ] R} {B : End ℂ V}
    {b : R} {c : J → R}
    (hB : ∀ v, F (B v) = regularOperator b (regularField D c) (F v)) (h : R) :
    (coefficientAverage m F h).comp B =
      coefficientAverage m F (b*h - ∑ j, D j (c j*h)) := by
  apply LinearMap.ext
  intro v
  change m (h * F (B v)) = _
  rw [hB]
  exact regular_transpose hm b c h _

omit hm in
/-- A regular weight may be incorporated in the test function.

Blueprint: harish_chandra.average_transpose
-/
theorem weighted_finite {K : Type*} [Group K] {G : ComplexAffineGroup K}
    {ρ : Representation ℂ K V} (hr : G.IsRational ρ) (q : Dual ℂ V) (m : Dual ℂ G.Coord)
    (hl : ∀ (k : K) (f g : G.Coord), (∀ x, G.point x g = G.point (k*x) f) → m g = m f)
    (d : G.Coord) (h : G.Coord) :
    coefficientAverage m ((LinearMap.mulLeft ℂ d).comp (inverseCoefficient hr q)) h ∈
      (finitePart ρ.dual).toSubmodule := by
  have he : coefficientAverage m ((LinearMap.mulLeft ℂ d).comp (inverseCoefficient hr q)) h =
      coefficientAverage m (inverseCoefficient hr q) (h*d) := by
    apply LinearMap.ext
    intro v
    exact congrArg m (mul_assoc h d (inverseCoefficient hr q v)).symm
  rw [he]
  exact finite_averages hr q m hl _

end Langlands.HarishChandra.Jacquet
