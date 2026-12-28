import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Diagonalization modulo a subspace -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Osborne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  (L : Submodule ℂ g) (hz : LinearMap.ker (killingForm ℂ g) ≤ L)

include hz

/-- Linear forms vanishing on a subspace containing the radical of
the Killing form are represented by elements of its orthogonal.

Blueprint: harish_chandra.osborne_diagonal
-/
theorem killing_lift (f : Dual ℂ g) (hf : ∀ Y ∈ L, f Y = 0) :
    ∃ X, (∀ Y, f Y = killingForm ℂ g X Y) ∧ ∀ Y ∈ L, killingForm ℂ g X Y = 0 := by
  have hr : f ∈ LinearMap.range (killingForm ℂ g).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    exact fun Y hY ↦ hf Y (hz hY)
  obtain ⟨t,ht⟩ := hr
  obtain ⟨X,rfl⟩ := (Module.evalEquiv ℂ g).surjective t
  have he (Y) : f Y = killingForm ℂ g X Y :=
    (LinearMap.congr_fun ht Y).symm.trans (LieModule.traceForm_comm ℂ g g Y X)
  exact ⟨X,he,fun Y hY ↦ (he Y).symm.trans (hf Y hY)⟩

set_option maxHeartbeats 1000000 in
/-- When the orthogonal is diagonal in the adjoint representation,
only diagonal coordinates survive modulo the given subspace.

Blueprint: harish_chandra.osborne_diagonal
-/
theorem diagonal_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℂ g) (A : Matrix ι ι g)
    (he : ∀ X j l, killingForm ℂ g X (A j l) = LinearMap.toMatrix e e (ad ℂ g X) j l)
    (hd : ∀ X, (∀ Y ∈ L, killingForm ℂ g X Y = 0) →
      ∀ j l, j ≠ l → LinearMap.toMatrix e e (ad ℂ g X) j l = 0) :
    (∀ j l, j ≠ l → A j l ∈ L) ∧ L ⊔ Submodule.span ℂ (Set.range fun j ↦ A j j) = ⊤ := by
  constructor
  · intro j l hj
    apply (Submodule.Quotient.mk_eq_zero L).mp
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
    obtain ⟨X,hX,hL⟩ := killing_lift L hz (f.comp L.mkQ) fun Y hY ↦ by
      rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero L).mpr hY,map_zero]
    exact (hX _).trans ((he X j l).trans (hd X hL j l hj))
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  refine bot_unique fun f hf ↦ ?_
  have hF := (Submodule.mem_dualAnnihilator f).mp hf
  obtain ⟨X,hX,hL⟩ := killing_lift L hz f fun Y hY ↦ hF Y (Submodule.mem_sup_left hY)
  have ha : ad ℂ g X = 0 := by
    apply (LinearMap.toMatrix e e).injective
    rw [map_zero]
    ext j l
    by_cases hh : j = l
    · subst l
      rw [← he,← hX]
      exact hF _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j,rfl⟩))
    exact hd X hL j l hh
  change f = 0
  refine LinearMap.ext fun Y ↦ (hX Y).trans ?_
  change LinearMap.trace ℂ g (ad ℂ g X * ad ℂ g Y) = 0
  rw [ha,zero_mul,map_zero]

end Langlands.HarishChandra.Osborne
