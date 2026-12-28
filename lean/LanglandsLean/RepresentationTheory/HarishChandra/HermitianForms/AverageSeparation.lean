import LanglandsLean.RepresentationTheory.HarishChandra.Duality.TracePairing
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.AlgebraicAverage

/-! # Separation by the algebraic average of a compact pairing -/

noncomputable section

open Langlands.RealCoveringGroups Representation
open scoped TensorProduct

namespace Langlands.HarishChandra

variable {K H V W E : Type*} [Group K] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {η : Representation ℂ H E}
  {G : ComplexAffineGroup K} {M : ComplexAffineGroup H}

set_option maxHeartbeats 650000 in
/-- The radical of the averaged pairing has no nonzero finite compact
submodule, by testing the trace against the transpose of a partial inverse.

Blueprint: harish_chandra.average_separation
-/
theorem average_separates (i : H →* K) (hr : G.IsRational ρ) (hM : M.IsReductive)
    (hi : ∀ f, G.Regular f → M.Regular (f ∘ i)) (hs : η.IsSemisimpleRepresentation)
    (p : IntertwiningMap (ρ.comp i) η) (hp : ∀ v, (∀ k, p (ρ k v) = 0) → v = 0)
    (Q L : Module.Dual ℂ (W ⊗[ℂ] V)) (hL : ∀ k t, L ((τ.tprod ρ) k t) = L t)
    (he : ∀ t ∈ (τ.tprod ρ).invariants, L t = Q t)
    (hj : ∀ (U : Subrepresentation ρ) [Module.Finite ℂ U.toSubmodule],
      ∀ b : IntertwiningMap η (U.toRepresentation.comp i),
      ∃ j : U.toRepresentation.dual.IntertwiningMap τ,
        ∀ f v, Q (j f ⊗ₜ[ℂ] v) = f (b (p v)))
    (v : V) (hv : ∀ w, L (w ⊗ₜ[ℂ] v) = 0) : v = 0 := by
  by_contra hn
  let R : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker (TensorProduct.curry L).flip
      apply_mem_toSubmodule k x hx := by
        refine LinearMap.ext fun w ↦ ?_
        change L (w ⊗ₜ[ℂ] ρ k x) = 0
        have ht := hL k (τ k⁻¹ w ⊗ₜ[ℂ] x)
        rw [Representation.tprod_apply, TensorProduct.map_tmul, ← Module.End.mul_apply, ← map_mul,
          mul_inv_cancel, map_one, Module.End.one_apply] at ht
        exact ht.trans (LinearMap.congr_fun (show (TensorProduct.curry L).flip x = 0 from hx) _) }
  obtain ⟨S, hvs, hS⟩ := hr.1 v
  let U := R ⊓ S
  have hU : Module.Finite ℂ U.toSubmodule := by
    have hle : U.toSubmodule ≤ S.toSubmodule := (inf_le_right : U ≤ S)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hvu : v ∈ U := ⟨LinearMap.ext hv, hvs⟩
  have hru : G.IsRational U.toRepresentation :=
    hr.in_coordinates U (LinearEquiv.refl ℂ U.toSubmodule)
  have hm : M.IsRational (U.toRepresentation.comp i) :=
    ⟨fun _ ↦ ⟨⊤, trivial, inferInstance⟩, fun u l ↦ hi _ (hru.2 u l)⟩
  let a : IntertwiningMap (U.toRepresentation.comp i) η :=
    ⟨p.toLinearMap.comp U.toSubmodule.subtype, fun k ↦ LinearMap.ext fun u ↦
      p.isIntertwining _ _ k u.val⟩
  have ha : a ≠ 0 := by
    intro hz
    exact hn (hp v fun k ↦ DFunLike.congr_fun hz (U.toRepresentation k ⟨v, hvu⟩))
  obtain ⟨b, hb⟩ := nonzero_trace_comp (hm.semisimple hM) hs a ha
  obtain ⟨j, hj'⟩ := hj U b
  let c : U.toRepresentation.IntertwiningMap ρ :=
    ⟨U.toSubmodule.subtype, fun _ ↦ rfl⟩
  obtain ⟨t, ht, hq⟩ := trace_on_identity c j Q (b.toLinearMap.comp a.toLinearMap)
    (fun f u ↦ hj' f u.val)
  apply hb
  rw [← hq, ← he _ ht]
  clear ht hq
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul f u =>
    have hu : (TensorProduct.curry L).flip u.val = 0 := u.property.1
    exact LinearMap.congr_fun hu (j f)

end Langlands.HarishChandra
