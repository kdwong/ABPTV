import LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Equivariance of the formal solution -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jet

variable {ι L U : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup U] [Module ℂ U] {S T : L →ₗ[ℂ] End ℂ U}
  {q : U} {B : L →ₗ[ℂ] Dual ℂ L}
  [Fintype ι] {e z : ι → L}
  (b : IsDualPair B e z)

variable {U' : Type*} [AddCommGroup U'] [Module ℂ U']
  {S' T' : L →ₗ[ℂ] End ℂ U'} {q' : U'}
  (α : End ℂ L) (ha : Function.Surjective α) (hb : ∀ X Y, B (α X) (α Y) = B X Y)
  (F : U →ₗ[ℂ] U') (hs : ∀ X u, F (S X u) = S' (α X) (F u))
  (ht : ∀ X u, F (T X u) = T' (α X) (F u))

include b ha hb hs

/-- Contraction is independent of a simultaneous isometry of the dual families.

Blueprint: harish_chandra.jet_equivariance
-/
theorem IsDualPair.contraction_map (v : L →ₗ[ℂ] U) (v' : L →ₗ[ℂ] U')
    (hv : ∀ X, F (v X) = v' (α X)) :
    F (contraction S e z v) = contraction S' e z v' := by
  have h₁ (i j : ι) : S' (α (z i)) (v' (B (z j) (α (e i)) • e j)) =
      S' (B (z j) (α (e i)) • α (z i)) (v' (e j)) := by
    rw [map_smul,map_smul,map_smul,LinearMap.smul_apply]
  have h₂ (j : ι) : ∑ i, B (z j) (α (e i)) • α (z i) = z j := by
    obtain ⟨Z,hZ⟩ := ha (z j)
    rw [← hZ]
    simp only [hb,← map_smul,← map_sum,b.right]
  simp only [contraction,map_sum,hs,hv]
  calc
    _ = ∑ i, ∑ j, S' (B (z j) (α (e i)) • α (z i)) (v' (e j)) := by
      simp only [← h₁,← map_sum,b.left]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← LinearMap.sum_apply,← map_sum,h₂]

include ht

/-- The same covariance holds for the fixed primitive.

Blueprint: harish_chandra.jet_equivariance
-/
theorem IsDualPair.primitive_map (m : ℕ) (v : L →ₗ[ℂ] U) (v' : L →ₗ[ℂ] U')
    (hv : ∀ X, F (v X) = v' (α X)) :
    F (primitive S T e z m v) = primitive S' T' e z m v' := by
  induction m generalizing v v' with
  | zero => exact map_zero F
  | succ m ih =>
    have he := b.contraction_map α ha hb F hs v v' hv
    rw [primitive,primitive,map_smul,map_add,he]
    congr 2
    apply ih
    intro X
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.flip_apply,
      map_sub,map_smul,hv,ht,he]

/-- Naturality of the solution in every order.

Blueprint: harish_chandra.jet_equivariance
-/
theorem IsDualPair.coefficient_map (hq : F q = q') (n : ℕ) :
    F (coefficient S T e z q n) = coefficient S' T' e z q' n := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    rw [coefficient,coefficient]
    apply b.primitive_map α ha hb F hs ht
    intro X
    simp only [LinearMap.neg_apply,LinearMap.flip_apply,map_neg,hs,ih]

end Langlands.HarishChandra.Jet
