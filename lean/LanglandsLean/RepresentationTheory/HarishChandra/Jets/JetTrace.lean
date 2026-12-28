import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetMoment

/-! # Change of the half trace in the nilradical equations -/

noncomputable section

open Module LieAlgebra

namespace Langlands.HarishChandra.Jet

variable {L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] {S T : L →ₗ[ℂ] End ℂ U} {y : End ℂ L}

set_option quotPrecheck false
local notation "W" => U × (Dual ℂ L →ₗ[ℂ] U)

private theorem trace_pair {κ : Type*} [Fintype κ] (d : Basis κ ℂ L)
    (hu : ∀ X, LinearMap.trace ℂ L (ad ℂ L X) = 0)
    {R R' : End ℂ U} {v w : W}
    (he : ∀ X, diagonal L (T X) w = -extension S y X v)
    (h₀ : moment S d R v = 0) (h₁ : moment S d R w = 0)
    (h₂ : moment (S+T) d R' w = 0) :
    R v.1 + (R' - R) w.1 = LinearMap.trace ℂ L y • v.1 := by
  have ht (i : κ) : T (d i) (w.2 (d.coord i)) =
      -(S (d i) (v.2 (d.coord i)) + d.coord i (y (d i)) • v.1 -
        v.2 ((d.coord i).comp (ad ℂ L (d i)))) := by
    rw [← (extension_apply _ _ _ _ _).2]
    exact congrArg (fun u : W ↦ u.2 (d.coord i)) (he (d i))
  simp only [moment_apply,LinearMap.add_apply,Finset.sum_add_distrib] at h₀ h₁ h₂
  have h₃ := sub_eq_zero.mpr (h₂.trans h₁.symm)
  simp only [ht,Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_smul,contract_trace,contract_ad d hu,sub_zero] at h₃
  rw [LinearMap.sub_apply]
  apply sub_eq_zero.mp
  convert (congrArg₂ (· + ·) h₃ h₀).trans (add_zero _) using 1
  abel

variable {ι : Type*} [Fintype ι] [Module.Finite ℂ L]
  {q : U} {B : L →ₗ[ℂ] Dual ℂ L} {e z : ι → L}

set_option maxHeartbeats 850000 in
/-- The contribution of the Levi action on the nilradical is exactly
its trace. This is the change from one normalized twist to the other.

Blueprint: harish_chandra.jet_trace
-/
theorem IsAffineAction.trace_shift (h : IsAffineAction S T q B) (b : IsDualPair B e z)
    (D : Submodule ℂ (End ℂ U)) (ht : ∀ X, T X ∈ D)
    (hr : ∀ A ∈ D, ∃ c : ℂ, A q = c • q)
    (hd : ∀ A ∈ D, ∀ X, A * S X - S X * A ∈ D)
    (hu : ∀ X, LinearMap.trace ℂ L (ad ℂ L X) = 0)
    (hy : ∀ X Y, y ⁅X,Y⁆ = ⁅y X,Y⁆ + ⁅X,y Y⁆)
    (R R' : End ℂ U) (hq : R q = 0) (hq' : R' q = 0)
    (hs : ∀ X u, R (S X u) = S X (R u) - S (y X) u)
    (hs' : ∀ X u, R' ((S+T) X u) = (S+T) X (R' u) - (S+T) (y X) u)
    (n : ℕ) :
    R (coefficient S T e z q n) + (R'-R) (coefficient S T e z q (n+1)) =
      LinearMap.trace ℂ L y • coefficient S T e z q n := by
  let d := finBasis ℂ L
  have h' := h.extension y hy D ht hr hd
  have hm (k : ℕ) := LinearMap.mem_ker.mp
    (moment_vanish d h.bracket hs hq _ (h'.coefficient_mem b k))
  have he := h'.order_le_add _ (h'.coefficient_mem b (n+1))
  rw [← extension_add] at he
  have hm' := LinearMap.mem_ker.mp (moment_vanish d h.affine hs' hq' _ he)
  have H := trace_pair (y := y) d hu (T := T) (h'.coefficient_eq b n)
    (hm n) (hm (n+1)) hm'
  simpa only [b.extension_fst y] using H

end Langlands.HarishChandra.Jet
