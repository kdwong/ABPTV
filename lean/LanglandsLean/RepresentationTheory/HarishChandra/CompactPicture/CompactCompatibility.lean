import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferential
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction

/-! # Agreement and covariance of the normalized action -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H g p l V E : Type*} [Group K] [Group H]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {G : ComplexAffineGroup K} {D : ComplexAffineGroup H} (i : H →* K)

/-- The coordinate ring pullback restricts each regular coefficient.

Blueprint: harish_chandra.compact_compatibility
-/
theorem regular_restriction (φ : G.Coord →ₐ[ℂ] D.Coord)
    (hi : ∀ k a, D.point k (φ a) = G.point (i k) a) (f : K → ℂ)
    (hf : G.Regular f) : D.Regular (f ∘ i) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨φ a, fun k ↦ (hi k a).trans (ha _)⟩

variable {M : HarishChandraPair H l} {η : Representation ℂ H E}
  {d : l →ₗ⁅ℂ⁆ Module.End ℂ E} (hη : IsGKModule M η d)
  (r : p →ₗ⁅ℂ⁆ l) (ν : LieCharacter ℂ l)

include hη

/-- On the compact intersection, the differential of a restricted
coefficient is the differential of its pullback.

Blueprint: harish_chandra.compact_compatibility
-/
theorem normalized_agreement (φ : G.Coord →ₐ[ℂ] M.group.Coord)
    (hi : ∀ k a, M.group.point k (φ a) = G.point (i k) a)
    {ρ : Representation ℂ K V} (hr : G.IsRational ρ) (q : IntertwiningMap (ρ.comp i) η)
    (U : p) (Z : G.Lie) (A : M.group.Lie)
    (ha : r U = M.embedding A) (hz : ν (r U) + halfTrace r U = 0)
    (ht : ∀ f, M.group.tangent A (φ f) = G.tangent Z f) (v : V) :
    action r ν d U (q v) = q (compactDifferential hr Z v) := by
  change d (r U) (q v) + (ν (r U) + halfTrace r U) • q v = _
  rw [hz, zero_smul, add_zero, ha]
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f ↦ ?_
  obtain ⟨a, ha', he⟩ := compactDifferential_spec hr Z v (f.comp q.toLinearMap)
  obtain ⟨b, hb, hd⟩ := hη.2.2 A (q v) f
  have heq : b = φ a := M.group.separates fun k ↦ by
    rw [hb, hi, ha']
    exact congrArg f (q.isIntertwining _ _ k v).symm
  rw [map_sub, sub_eq_zero, ← hd, heq, ht]
  exact he

/-- Conjugation covariance of the normalized action follows from
covariance of the inducing representation and equality of the two twists.

Blueprint: harish_chandra.compact_compatibility
-/
theorem normalized_covariance (k : H) (U W : p)
    (hr : r W = M.adjoint k (r U))
    (hc : ν (r W) + halfTrace r W = ν (r U) + halfTrace r U) (x : E) :
    action r ν d W (η k x) = η k (action r ν d U x) := by
  change d (r W) (η k x) + (ν (r W) + halfTrace r W) • η k x =
    η k (d (r U) x + (ν (r U) + halfTrace r U) • x)
  rw [hc, hr, map_add, hη.2.1, map_smul]

end Langlands.HarishChandra.Parabolic
