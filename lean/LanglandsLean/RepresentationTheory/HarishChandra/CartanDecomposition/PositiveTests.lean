import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CartanOrbit

/-! # Positive generators and Cartan forms -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra LieModule

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {s V : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [AddCommGroup V] [Module ℂ V] (t : LieSubalgebra ℂ s) [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing on the positive algebra is tested on eigenvectors of positive degree.

Blueprint: harish_chandra.positive_tests
-/
theorem positive_tests (H : t) (f : s →ₗ[ℂ] V)
    (hf : ∀ X : positiveRootSubalgebra t H, ∀ c : ℂ, 0 < c.re →
      ⁅(H : s),(X : s)⁆ = c • (X : s) → f X = 0) :
    ∀ X : positiveRootSubalgebra t H, f X = 0 := by
  suffices he : (positiveRootSubalgebra t H).toSubmodule ≤ LinearMap.ker f from
    fun X ↦ he X.property
  simp only [positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
  intro x hx
  have hx' : x ∈ rootSpace t (a : t → ℂ) := hx
  have hn : x ∈ positiveRootSubalgebra t H := by
    change x ∈ ⨆ b : Dual ℂ t, ⨆ (_ : 0 < (b H).re), rootSpace t (b : t → ℂ)
    exact LieSubmodule.mem_iSup_of_mem a (LieSubmodule.mem_iSup_of_mem ha hx')
  exact hf ⟨x,hn⟩ (a H) ha (IsKilling.lie_eq_smul_of_mem_rootSpace hx' H)

/-- The Cartan operators commute in every representation.

Blueprint: harish_chandra.positive_tests
-/
theorem cartan_commute (σ : s →ₗ⁅ℂ⁆ End ℂ V) (X Y : t) (v : V) :
    σ X (σ Y v) = σ Y (σ X v) := by
  have he := congrArg (σ.comp t.incl) (trivial_lie_zero t t X Y)
  rw [map_zero,(σ.comp t.incl).map_lie,LieRing.of_associative_ring_bracket,
    sub_eq_zero] at he
  exact LinearMap.congr_fun he v

/-- A simultaneous eigenform determines a Cartan character.

Blueprint: harish_chandra.positive_tests
-/
theorem cartan_character (σ : s →ₗ⁅ℂ⁆ End ℂ V) (f : Dual ℂ V) (hf : f ≠ 0)
    (he : ∀ X : t, ∃ c : ℂ, ∀ v, f (σ X v) = c • f v) :
    ∃ χ : t →ₗ⁅ℂ⁆ ℂ, ∀ (X : t) v, f (σ X v) = χ X • f v := by
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp hf
  change f w ≠ 0 at hw
  let a : Dual ℂ t := (f w)⁻¹ • f.comp ((LinearMap.applyₗ w).comp (σ.comp t.incl).toLinearMap)
  refine ⟨⟨a,fun {X Y} ↦ by
    change a ⁅X,Y⁆ = ⁅a X,a Y⁆
    rw [trivial_lie_zero,map_zero,Ring.lie_def,mul_comm,sub_self]⟩,fun X v ↦ ?_⟩
  obtain ⟨c,hc⟩ := he X
  change f (σ X v) = ((f w)⁻¹ * f (σ X w)) • f v
  rw [hc,hc,smul_eq_mul c (f w),mul_comm c,inv_mul_cancel_left₀ hw]

end Langlands.HarishChandra.Jacquet
