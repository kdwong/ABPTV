import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InverseCoefficient

/-! # Regular averages belong to the compact finite dual -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

/-- Linear dependence of an averaged coefficient on its test function.

Blueprint: harish_chandra.coefficient_average
-/
def coefficientAverage {R : Type*} [CommRing R] [Algebra ℂ R] (m : Dual ℂ R)
    (F : V →ₗ[ℂ] R) : R →ₗ[ℂ] Dual ℂ V where
  toFun h := m.comp ((LinearMap.mulLeft ℂ h).comp F)
  map_add' h g := LinearMap.ext fun v ↦ by
    change m ((h+g) * F v) = m (h * F v) + m (g * F v)
    rw [add_mul,map_add]
  map_smul' z h := LinearMap.ext fun v ↦ by
    change m ((z • h) * F v) = z • m (h * F v)
    rw [smul_mul_assoc,map_smul]

open scoped TensorProduct

/-- The left translates of a regular function lie in a finite-dimensional space.

Blueprint: harish_chandra.finite_averages
-/
theorem finite_left_translates (f : G.Coord) :
    ∃ U : Submodule ℂ G.Coord, Module.Finite ℂ U ∧ ∀ k : K, ∃ g ∈ U,
      ∀ x, G.point x g = G.point (k*x) f := by
  have h (t : G.Coord ⊗[ℂ] G.Coord) :
      ∃ U : Submodule ℂ G.Coord, Module.Finite ℂ U ∧ ∀ k : K,
        TensorProduct.lid ℂ G.Coord ((G.point k).toLinearMap.rTensor G.Coord t) ∈ U := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨⊥,inferInstance,by simp⟩
    | tmul x y =>
      refine ⟨Submodule.span ℂ {y},inferInstance,fun k ↦ ?_⟩
      rw [LinearMap.rTensor_tmul,TensorProduct.lid_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
    | add x y hx hy =>
      obtain ⟨U,hU,hu⟩ := hx
      obtain ⟨W,hW,hw⟩ := hy
      refine ⟨U ⊔ W,inferInstance,fun k ↦ ?_⟩
      rw [map_add,map_add]
      exact Submodule.mem_sup.mpr ⟨_,hu k,_,hw k,rfl⟩
  obtain ⟨U,hU,hu⟩ := h (Coalgebra.comul (R := ℂ) f)
  exact ⟨U,hU,fun k ↦ ⟨_,hu k,fun x ↦
    (G.contraction_coefficient _ _ (G.point x).toLinearMap).trans
      (G.point_mul k x f).symm⟩⟩

/-- Left invariance of the mean implies compact finiteness of each average.

Blueprint: harish_chandra.finite_averages
-/
theorem finite_averages (h : G.IsRational ρ) (q : Dual ℂ V) (m : Dual ℂ G.Coord)
    (hm : ∀ (k : K) (f g : G.Coord), (∀ x, G.point x g = G.point (k*x) f) → m g = m f)
    (f : G.Coord) :
    coefficientAverage m (inverseCoefficient h q) f ∈ (finitePart ρ.dual).toSubmodule := by
  let F := inverseCoefficient h q
  let L := coefficientAverage m F
  obtain ⟨U,hU,hu⟩ := finite_left_translates f
  let S := U.map L
  have hs (k : K) : ρ.dual k (L f) ∈ S := by
    obtain ⟨g,hg,he⟩ := hu k⁻¹
    refine ⟨g,hg,LinearMap.ext fun v ↦ ?_⟩
    change m (g * F v) = m (f * F (ρ k⁻¹ v))
    symm
    apply hm k
    intro x
    unfold F
    rw [map_mul,map_mul,he,inv_mul_cancel_left,inverseCoefficient_point,
      inverseCoefficient_point,mul_inv_rev,map_mul,End.mul_apply]
  let B := Submodule.span ℂ (Set.range fun k ↦ ρ.dual k (L f))
  have hb (k : K) : ρ.dual k (L f) ∈ B := Submodule.subset_span ⟨k,rfl⟩
  have hle : B ≤ S := Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact hs k)
  have ht (k : K) : B ≤ B.comap (ρ.dual k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact (show ρ.dual k (ρ.dual x (L f)) ∈ B by rw [← End.mul_apply,← map_mul]; exact hb _)
  refine ⟨⟨B,fun k _ hx ↦ ht k hx⟩,?_,Module.Finite.of_injective
    (Submodule.inclusion hle) (Submodule.inclusion_injective hle)⟩
  change L f ∈ B
  simpa only [map_one,End.one_apply] using hb 1

end Langlands.HarishChandra.Jacquet
