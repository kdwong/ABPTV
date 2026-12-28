import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ReductiveEmbedding
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.LieCentralizer
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights

/-! # The Killing form on a centralizer and its fixed subalgebra -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Parabolic.HasRelativeWeights

variable {V I g : Type*} [AddCommGroup V] [Module ℝ V] [LieRing g] [LieAlgebra ℂ g]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}
  (h : HasRelativeWeights D γ) (A : Set V)

include h

private theorem perpendicular {Z : g} (hz : Z ∈ lieCentralizer (D '' A))
    (ho : ∀ X ∈ lieCentralizer (D '' A), killingForm ℂ g Z X = 0) (Y : g) :
    killingForm ℂ g Z Y = 0 := by
  suffices ⊤ ≤ LinearMap.ker (killingForm ℂ g Z) from this Submodule.mem_top
  apply le_trans h
  refine Submodule.span_le.mpr ?_
  rintro X ⟨f,_,hf⟩
  change killingForm ℂ g Z X = 0
  by_cases ha : ∀ v ∈ A, f v = 0
  · refine ho X ?_
    rw [mem_lieCentralizer]
    rintro _ ⟨v,hv,rfl⟩
    rw [hf,ha v hv,Complex.ofReal_zero,zero_smul]
  push Not at ha
  obtain ⟨v,hv,hv'⟩ := ha
  have hh : ⁅Z,D v⁆ = 0 := by
    rw [← lie_skew,(mem_lieCentralizer _ _).mp hz _ ⟨v,hv,rfl⟩,neg_zero]
  have hh' : (f v : ℂ) • killingForm ℂ g Z X = 0 := by
    rw [← map_smul,← hf,killingForm,← LieModule.traceForm_apply_lie_apply,hh,
      map_zero,LinearMap.zero_apply]
  exact (smul_eq_zero.mp hh').resolve_left (Complex.ofReal_ne_zero.mpr hv')

variable [Module.Finite ℂ g] [HasCentralRadical ℂ g]

/-- A centralizer of any set of the split directions is reductive.

Blueprint: harish_chandra.reductive_centralizer
-/
theorem centralizer_reductive : HasCentralRadical ℂ (lieCentralizer (D '' A)) := by
  refine reductive_embedding (lieCentralizer (D '' A)).incl (fun _ _ ↦ Subtype.ext) ?_
  intro Z hz
  exact perpendicular h A Z.property (fun X hx ↦ hz ⟨X,hx⟩)

set_option maxHeartbeats 1100000 in
/-- Reductivity also holds on the intersection with the fixed algebra.

Blueprint: harish_chandra.reductive_centralizer
-/
theorem intersection_reductive (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (ht : ∀ v, θ (D v) = -D v)
    {l : Type*} [LieRing l] [LieAlgebra ℂ l]
    (j : l →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)
    (he : ∀ X, (∃ Y, j Y = X) ↔ X ∈ lieCentralizer (D '' A) ∧ θ X = X) :
    HasCentralRadical ℂ l := by
  refine reductive_embedding j hj ?_
  intro Z hz
  obtain ⟨hz',hθ⟩ := (he (j Z)).mp ⟨Z,rfl⟩
  refine perpendicular h A hz' ?_
  intro X hx
  have htx : θ X ∈ lieCentralizer (D '' A) := by
    rw [mem_lieCentralizer]
    rintro _ ⟨v,hv,rfl⟩
    have hh := congrArg θ ((mem_lieCentralizer _ _).mp hx _ ⟨v,hv,rfl⟩)
    rw [θ.map_lie,ht,neg_lie,map_zero,neg_eq_zero] at hh
    exact hh
  obtain ⟨W,hw⟩ := (he (X+θ X)).mpr ⟨(lieCentralizer _).add_mem hx htx,
    by rw [map_add,hi,add_comm]⟩
  have hk := killingForm_of_equiv_apply θ (j Z) X
  rw [hθ] at hk
  have h₁ := hz W
  rw [hw,map_add,hk,← two_smul ℂ] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left two_ne_zero

end Langlands.HarishChandra.Parabolic.HasRelativeWeights
