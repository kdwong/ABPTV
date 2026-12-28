import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInduction
import Mathlib.Tactic.Ring

/-! # Parabolic half traces and the compact complement -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Trace computed using any resolution of the identity by two summands.

Blueprint: harish_chandra.parabolic_traces
-/
theorem trace_decomposition {M U W : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ M] [Module.Finite ℂ U] [Module.Finite ℂ W]
    (i : U →ₗ[ℂ] M) (j : W →ₗ[ℂ] M) (a : M →ₗ[ℂ] U) (b : M →ₗ[ℂ] W)
    (h : ∀ x, x = i (a x) + j (b x)) (T : Module.End ℂ M) :
    LinearMap.trace ℂ M T = LinearMap.trace ℂ U (a.comp (T.comp i)) +
      LinearMap.trace ℂ W (b.comp (T.comp j)) := by
  rw [LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' (T.comp j) b, ← map_add]
  exact congrArg _ (LinearMap.ext fun x ↦ by
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, ← map_add, ← h])

variable {K p l g : Type*} [Group K] [LieRing p] [LieAlgebra ℂ p]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  (r : p →ₗ⁅ℂ⁆ l) (t : l →ₗ⁅ℂ⁆ p)

/-- The parabolic adjoint trace is twice the half density character
when the Levi is unimodular.

Blueprint: harish_chandra.parabolic_traces
-/
theorem trace_parabolic [Module.Finite ℂ p] (ht : ∀ Z, r (t Z) = Z)
    (hl : ∀ Z, LinearMap.trace ℂ l (ad ℂ l Z) = 0) (A : p) :
    LinearMap.trace ℂ p (ad ℂ p A) = 2 * halfTrace r A := by
  have : Module.Finite ℂ l := Module.Finite.of_surjective r.toLinearMap (fun Z ↦ ⟨t Z, ht Z⟩)
  let i := r.ker.toSubmodule.subtype
  let a : p →ₗ[ℂ] r.ker := (LinearMap.id - t.toLinearMap.comp r.toLinearMap).codRestrict
    r.ker.toSubmodule fun X ↦ by
      change r (X - t (r X)) = 0
      rw [map_sub, ht, sub_self]
  have he (X : p) : X = i (a X) + t (r X) := (sub_add_cancel X (t (r X))).symm
  have hu : a.comp ((ad ℂ p A).comp i) = LieModule.toEnd ℂ p r.ker A := by
    refine LinearMap.ext fun X ↦ Subtype.ext ?_
    change ⁅A, X.val⁆ - t (r ⁅A, X.val⁆) = ⁅A, X.val⁆
    rw [r.map_lie, show r X.val = 0 from X.property, lie_zero, map_zero, sub_zero]
  have hv : r.toLinearMap.comp ((ad ℂ p A).comp t.toLinearMap) = ad ℂ l (r A) := by
    refine LinearMap.ext fun Z ↦ ?_
    change r ⁅A, t Z⁆ = ⁅r A, Z⁆
    rw [r.map_lie, ht]
  rw [trace_decomposition i t.toLinearMap a r.toLinearMap he, hu, hv, hl, add_zero]
  change LinearMap.trace ℂ r.ker (LieModule.toEnd ℂ p r.ker A) =
    2 * ((1 / 2 : ℂ) * LinearMap.trace ℂ r.ker (LieModule.toEnd ℂ p r.ker A))
  ring

private theorem trace_projection {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (b D : Module.End ℂ U) (hb : ∀ x, b (b x) = b x) (hD : LinearMap.trace ℂ U D = 0)
    (ha : ∀ x, b x = 0 → b (D x) = D x) : LinearMap.trace ℂ U (b.comp D) = 0 := by
  let e := LinearMap.id - b
  have hi : e.comp e = e := by
    apply LinearMap.ext
    intro x
    change (x - b x) - b (x - b x) = x - b x
    rw [map_sub, hb, sub_self, sub_zero]
  have he : e.comp (D.comp e) = 0 := by
    apply LinearMap.ext
    intro x
    change D (x - b x) - b (D (x - b x)) = 0
    rw [ha _ (by rw [map_sub, hb, sub_self]), sub_self]
  have hz : LinearMap.trace ℂ U (e.comp D) = 0 := by
    calc
      _ = LinearMap.trace ℂ U ((e.comp e).comp D) := by rw [hi]
      _ = LinearMap.trace ℂ U ((e.comp D).comp e) := by
        rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm' e (e.comp D)]
      _ = 0 := by rw [LinearMap.comp_assoc, he, map_zero]
  unfold e at hz
  rw [LinearMap.sub_comp, LinearMap.id_comp, map_sub, hD, zero_sub, neg_eq_zero] at hz
  exact hz

set_option maxHeartbeats 750000 in
/-- Compute the compact trace from the Iwasawa splitting with a complement
stable under the compact Levi algebra.

Blueprint: harish_chandra.parabolic_traces
-/
theorem trace_compact (P : HarishChandraPair K g) (j : p →ₗ⁅ℂ⁆ g)
    (u : g →ₗ[ℂ] p) (s : g →ₗ[ℂ] P.group.Lie) (ht : ∀ Z, r (t Z) = Z)
    (hs : ∀ X, X = j (u X) + P.embedding (s X)) (hu : ∀ A, u (j A) = A)
    (hc : ∀ X Z, s (P.embedding Z) = 0 →
      s (P.embedding ⁅s X, Z⁆) = ⁅s X, Z⁆)
    (hg : ∀ X, LinearMap.trace ℂ g (ad ℂ g X) = 0)
    (hk : ∀ Z, LinearMap.trace ℂ P.group.Lie (ad ℂ P.group.Lie Z) = 0)
    (hl : ∀ Z, LinearMap.trace ℂ l (ad ℂ l Z) = 0) (X : g) :
    LinearMap.trace ℂ P.group.Lie
      (s.comp ((ad ℂ g X).comp P.embedding.toLinearMap)) = -(2 * halfTrace r (u X)) := by
  have := P.finite
  have : Module.Finite ℂ p :=
    Module.Finite.of_surjective u (fun A ↦ ⟨j A, hu A⟩)
  have : Module.Finite ℂ P.group.Lie :=
    Module.Finite.of_injective P.embedding.toLinearMap P.injective
  have hj (A : p) : s (j A) = 0 := by
    have h := hs (j A)
    rw [hu] at h
    apply P.injective
    rw [map_zero]
    exact add_left_cancel (h.symm.trans (add_zero (j A)).symm)
  have hsk (Y : g) : s (P.embedding (s Y)) = s Y := by
    have h := congrArg s (hs Y)
    rw [map_add, hj, zero_add] at h
    exact h.symm
  have hpar (A : p) :
      LinearMap.trace ℂ P.group.Lie
        (s.comp ((ad ℂ g (j A)).comp P.embedding.toLinearMap)) = -(2 * halfTrace r A) := by
    have he : u.comp ((ad ℂ g (j A)).comp j.toLinearMap) = ad ℂ p A := by
      apply LinearMap.ext
      intro Y
      change u ⁅j A,j Y⁆ = ⁅A,Y⁆
      rw [← j.map_lie, hu]
    have h := trace_decomposition j.toLinearMap P.embedding.toLinearMap u s hs (ad ℂ g (j A))
    rw [hg, he, trace_parabolic r t ht hl] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hkc : LinearMap.trace ℂ P.group.Lie
      (s.comp ((ad ℂ g (P.embedding (s X))).comp P.embedding.toLinearMap)) = 0 := by
    have he : (ad ℂ g (P.embedding (s X))).comp P.embedding.toLinearMap =
        P.embedding.toLinearMap.comp (ad ℂ P.group.Lie (s X)) :=
      LinearMap.ext fun Z ↦ (P.embedding.map_lie (s X) Z).symm
    rw [he, ← LinearMap.comp_assoc]
    exact trace_projection (s.comp P.embedding.toLinearMap) _ (fun Z ↦ hsk (P.embedding Z))
      (hk _) (hc X)
  conv_lhs => rw [hs X, map_add, LinearMap.add_comp, LinearMap.comp_add, map_add]
  rw [hpar, hkc, add_zero]

end Langlands.HarishChandra.Parabolic
