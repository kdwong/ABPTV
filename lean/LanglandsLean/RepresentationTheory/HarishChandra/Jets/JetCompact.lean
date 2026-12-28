import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetPrecomposition

/-! # Equivariance of the formal evaluation under the compact Levi -/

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

variable {ι : Type*} [Fintype ι] {e z : ι → L}

/-- Equivariance of each coefficient follows from the two infinitesimal
actions and equivariance of the initial evaluation.

Blueprint: harish_chandra.jet_compact
-/
theorem evaluation_equivariant (h : IsAffineAction S T q B) (b : IsDualPair B e z)
    (hn : q ≠ 0) (α : End ℂ L) (ha : Function.Surjective α)
    (k k' : End ℂ V) (a : End ℂ E) (hk : ∀ v, k' (k v) = v)
    (hq : ∀ v, a (q (k' v)) = q v)
    (hd : ∀ X v, k' (D (α X) v) = D X (k' v))
    (hd' : ∀ X v, k' (D' (α X) v) = D' X (k' v)) (n : ℕ) (v : V) :
    coefficient S T e z q n (k v) = a (coefficient S T e z q n v) := by
  let F := (LinearMap.llcomp ℂ V E E a).comp (precomposition E k')
  have hf : F q = q := LinearMap.ext hq
  have hs (X : L) (u : V →ₗ[ℂ] E) : F (S X u) = S (α X) (F u) := by
    refine LinearMap.ext fun v ↦ ?_
    change a (u (D X (k' v))) = a (u (k' (D (α X) v)))
    rw [hd]
  have ht (X : L) (u : V →ₗ[ℂ] E) : F (T X u) = T (α X) (F u) := by
    refine LinearMap.ext fun v ↦ ?_
    change a (u (D' X (k' v) - D X (k' v))) = a (u (k' (D' (α X) v - D (α X) v)))
    rw [map_sub k',hd,hd']
  have he (X Y : L) : T X (S Y q) = B Y X • q := by
    have hu := h.graded X Y 0 q (mem_order S q 0)
    rw [h.initial,map_zero,sub_zero,order,Submodule.mem_bot,sub_eq_zero] at hu
    exact hu
  have hb (X Y : L) : B (α X) (α Y) = B X Y := by
    apply smul_left_injective ℂ hn
    have he' := congrArg F (he Y X)
    rw [ht,hs,hf,he,map_smul,hf] at he'
    exact he'
  have hv := LinearMap.congr_fun (b.coefficient_map α ha hb F hs ht hf n) (k v)
  change a (coefficient S T e z q n (k' (k v))) = _ at hv
  rw [hk] at hv
  exact hv.symm

end Langlands.HarishChandra.Jet
