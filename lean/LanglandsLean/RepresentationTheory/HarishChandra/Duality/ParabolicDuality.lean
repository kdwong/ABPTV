import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactPairing
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DualEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.InvariantPairing
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.TraceInvariance

/-! # Contragredients of normalized induction in the algebraic category -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)
open scoped TensorProduct

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H g p l V W E : Type*} [Group K] [Group H]
  [LieRing g] [LieAlgebra ℂ g] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {M : HarishChandraPair H l}
  {η : Representation ℂ H E} {d : l →ₗ⁅ℂ⁆ Module.End ℂ E} (hη : IsGKModule M η d)
  (r : p →ₗ⁅ℂ⁆ l) (ν : LieCharacter ℂ l)

/-- Only the sum of the two half traces remains in the pairing of
the normalized actions for dual inducing data.

Blueprint: harish_chandra.parabolic_duality
-/
theorem dual_trace (A : p) (f : (finitePart η.dual).toSubmodule) (x : E) :
    (action r (dualCharacter ν) (dualLie hη) A f).val x + f.val (action r ν d A x) =
      2 * halfTrace r A * f.val x := by
  change -f.val (d (r A) x) + (-ν (r A) + halfTrace r A) * f.val x +
    f.val (d (r A) x + (ν (r A) + halfTrace r A) • x) = _
  rw [map_add, map_smul, smul_eq_mul]
  ring

variable {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}
  (h : IsGKModule P ρ σ) (h' : IsGKModule P τ δ)
  (i : H →* K) (j : p →ₗ⁅ℂ⁆ g) (u : g →ₗ[ℂ] p) (s : g →ₗ[ℂ] P.group.Lie)
  (ev : IntertwiningMap (ρ.comp i) η) (ev' : IntertwiningMap (τ.comp i) (dual η))
  (hadm : M.group.FiniteMultiplicities η)
  (hi : ∀ f, P.group.Regular f → M.group.Regular (f ∘ i))
  (hs : ∀ v, (∀ k, ev (ρ k v) = 0) → v = 0)
  (hs' : ∀ w, (∀ k, ev' (τ k w) = 0) → w = 0)
  (ha : ∀ f, IsCompactSection P.group i η f → ∃ v, ∀ k, ev (ρ k v) = f k)
  (ha' : ∀ f, IsCompactSection P.group i (dual η) f → ∃ w, ∀ k, ev' (τ k w) = f k)
  (hd : ∀ A v, ev (σ (j A) v) = action r ν d A (ev v))
  (hd' : ∀ A w, ev' (δ (j A) w) = action r (dualCharacter ν) (dualLie hη) A (ev' w))
  (hu : ∀ X, X = j (u X) + P.embedding (s X))
  (ht : ∀ X, LinearMap.trace ℂ P.group.Lie
    (s.comp ((ad ℂ g X).comp P.embedding.toLinearMap)) = -(2 * halfTrace r (u X)))

include h h' hadm hi hs hs' ha ha' hd hd' hu ht

set_option maxHeartbeats 1200000 in
/-- The compact average of the pairing of evaluations is nondegenerate
and invariant for both actions.

Blueprint: harish_chandra.parabolic_duality
-/
theorem normalized_pairing (Q : Module.Dual ℂ (W ⊗[ℂ] V))
    (hQ : ∀ w v, Q (w ⊗ₜ[ℂ] v) = (ev' w).val (ev v)) :
    ∃ B : W →ₗ[ℂ] Module.Dual ℂ V,
      (∀ t ∈ (τ.tprod ρ).invariants, TensorProduct.lift B t = Q t) ∧
      (∀ k w v, B (τ k w) v = B w (ρ k⁻¹ v)) ∧
      (∀ X w v, B (δ X w) v = -B w (σ X v)) ∧
      (∀ v, (∀ w, B w v = 0) → v = 0) ∧
      (∀ w, (∀ v, B w v = 0) → w = 0) := by
  have hT := tensor h' h
  obtain ⟨L, ⟨hL, he⟩, _⟩ := existsUnique_average (hT.1.semisimple P.reductive) Q
  obtain ⟨hx, hy⟩ := compact_pairing i hη hadm hi h.1 h'.1 ev ev' hs hs' ha ha' Q L hQ hL he
  have hp (A : p) (t : W ⊗[ℂ] V) :
      Q (diagonal δ σ (j A) t) = 2 * halfTrace r A * Q t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
    | tmul w v =>
      rw [diagonal_tmul, map_add, hQ, hQ, hQ, hd, hd']
      exact dual_trace hη r ν A (ev' w) (ev v)
  have hLie := average_invariant hT j.toLinearMap u s (fun A ↦ 2 * halfTrace r A)
    Q hu hp ht L hL he
  refine ⟨TensorProduct.curry L, ?_, ?_, ?_, hx, hy⟩
  · have hc : TensorProduct.lift (TensorProduct.curry L) = L :=
      TensorProduct.ext' fun _ _ ↦ rfl
    rw [hc]
    exact he
  · intro k w v
    have hv := hL k (w ⊗ₜ[ℂ] ρ k⁻¹ v)
    rw [Representation.tprod_apply, TensorProduct.map_tmul, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply] at hv
    exact hv
  · intro X w v
    have hv := hLie X (w ⊗ₜ[ℂ] v)
    rw [diagonal_tmul, map_add] at hv
    exact eq_neg_of_add_eq_zero_left hv

set_option maxHeartbeats 850000 in
/-- The normalized induction of the finite dual with opposite parameter
realizes the contragredient. The isomorphism is the averaged pairing.

Blueprint: harish_chandra.parabolic_duality
-/
theorem induced_dual (hV : P.group.FiniteMultiplicities ρ) :
    ∃ (B : W →ₗ[ℂ] Module.Dual ℂ V)
      (e : Representation.Equiv (joint τ δ) (joint (dual ρ) (dualLie h))),
      (∀ w v, (e w).val v = B w v) ∧
      ∀ Q : Module.Dual ℂ (W ⊗[ℂ] V), (∀ w v, Q (w ⊗ₜ[ℂ] v) = (ev' w).val (ev v)) →
        ∀ t ∈ (τ.tprod ρ).invariants, TensorProduct.lift B t = Q t := by
  let Q : Module.Dual ℂ (W ⊗[ℂ] V) := TensorProduct.lift
    (((LinearMap.llcomp ℂ V E ℂ).flip ev.toLinearMap).comp
      ((finitePart η.dual).toSubmodule.subtype.comp ev'.toLinearMap))
  have hQ (w : W) (v : V) : Q (w ⊗ₜ[ℂ] v) = (ev' w).val (ev v) := rfl
  obtain ⟨B, he, hk, hg, hx, hy⟩ := normalized_pairing hη r ν h h' i j u s ev ev'
    hadm hi hs hs' ha ha' hd hd' hu ht Q hQ
  obtain ⟨e, hv⟩ := dual_of_pairing h hV h' B hk hg hx hy
  refine ⟨B, e, hv, fun Q' hQ' ↦ ?_⟩
  have : Q' = Q := TensorProduct.ext' fun w v ↦ (hQ' w v).trans (hQ w v).symm
  rw [this]
  exact he

end Langlands.HarishChandra.Parabolic
