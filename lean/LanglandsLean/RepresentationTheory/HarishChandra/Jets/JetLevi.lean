import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetPrecomposition

/-! # The shift on the inducing module -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Jet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L E V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {D D' : L →ₗ⁅ℂ⁆ End ℂ V} {q : V →ₗ[ℂ] E} {B : L →ₗ[ℂ] Dual ℂ L}

set_option quotPrecheck false
local notation "S" => ((precomposition E).comp D.toLinearMap)
local notation "M" => (D'.toLinearMap - D.toLinearMap)
local notation "T" => ((precomposition E).comp M)

private def difference (A : End ℂ V) (C : End ℂ E) : End ℂ (V →ₗ[ℂ] E) :=
  precomposition E A - LinearMap.llcomp ℂ V E E C

private theorem difference_commute {A : End ℂ V} (C : End ℂ E) {y : End ℂ L}
    (hc : ∀ X, ⁅A,D X⁆ = D (y X)) (X : L) (u : V →ₗ[ℂ] E) :
    difference A C (S X u) = S X (difference A C u) - S (y X) u := by
  refine LinearMap.ext fun v ↦ ?_
  change u (D X (A v)) - C (u (D X v)) =
    u (A (D X v)) - C (u (D X v)) - u (D (y X) v)
  rw [← hc]
  change _ = _ - u (A (D X v) - D X (A v))
  rw [map_sub]
  abel

variable {ι : Type*} [Fintype ι] [Module.Finite ℂ L] {e z : ι → L}

set_option maxHeartbeats 1000000 in
/-- The infinitesimal identity on the inducing space, with the full
trace of the action on the nilradical.

Blueprint: harish_chandra.jet_levi
-/
theorem evaluation_trace (h : IsAffineAction S T q B) (b : IsDualPair B e z)
    (R : Submodule ℂ (End ℂ V)) (ht : ∀ X, M X ∈ R)
    (hr : ∀ A ∈ R, ∃ c : ℂ, ∀ v, q (A v) = c • q v)
    (hd : ∀ A ∈ R, ∀ X, ⁅D X,A⁆ ∈ R)
    (hu : ∀ X, LinearMap.trace ℂ L (ad ℂ L X) = 0) (y : End ℂ L)
    (hy : ∀ X Y, y ⁅X,Y⁆ = ⁅y X,Y⁆ + ⁅X,y Y⁆)
    (A A' : End ℂ V) (C C' : End ℂ E) (hq : ∀ v, q (A v) = C (q v))
    (hq' : ∀ v, q (A' v) = C' (q v))
    (hc : ∀ X, ⁅A,D X⁆ = D (y X)) (hc' : ∀ X, ⁅A',D' X⁆ = D' (y X)) (n : ℕ) (v : V) :
    let u := coefficient S T e z q
    u n (A v) + u (n+1) ((A'-A) v) =
      C (u n v) + LinearMap.trace ℂ L y • u n v + (C'-C) (u (n+1) v) := by
  let u := coefficient S T e z q
  obtain ⟨h₁,h₂,h₃⟩ := precomposition_space (D' := D') R ht hr hd
  have hs : S + T = (precomposition E).comp D'.toLinearMap := by
    rw [LinearMap.comp_sub]
    abel
  have he := h.trace_shift b _ h₁ h₂ h₃ hu hy (difference A C) (difference A' C')
    (LinearMap.ext fun v ↦ sub_eq_zero.mpr (hq v))
    (LinearMap.ext fun v ↦ sub_eq_zero.mpr (hq' v)) (difference_commute C hc)
    (by rw [hs]; exact difference_commute C' hc') n
  have hf : u n (A v) - C (u n v) + (u (n+1) (A' v) - C' (u (n+1) v) -
      (u (n+1) (A v) - C (u (n+1) v))) = LinearMap.trace ℂ L y • u n v :=
    LinearMap.congr_fun he v
  change u n (A v) + u (n+1) ((A'-A) v) = C (u n v) +
    LinearMap.trace ℂ L y • u n v + (C'-C) (u (n+1) v)
  rw [← hf,LinearMap.sub_apply,map_sub,LinearMap.sub_apply]
  abel

end Langlands.HarishChandra.Jet
