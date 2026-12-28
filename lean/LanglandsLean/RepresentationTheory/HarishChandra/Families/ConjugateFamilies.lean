import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RealCompactEquivalence
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateInfinitesimal
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # Extension of a real equivalence on the inducing spaces -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L Ω Ω' H K p l g E F V W J : Type*} [Group L] [Group H] [Group K] [Fintype J]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {π : Representation ℂ K W} {τ' : Representation ℂ H F}
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {Z : J → P.group.Lie} {s : L →* H}
  {j : p →ₗ⁅ℂ⁆ g} {r : p →ₗ⁅ℂ⁆ l} {U : Set g} {Y : Set p}
  {ν : Ω → LieCharacter ℂ l} {d : Ω → l →ₗ⁅ℂ⁆ End ℂ E}
  {η : Ω' → LieCharacter ℂ l} {d' : Ω' → l →ₗ⁅ℂ⁆ End ℂ F}
  {σ : Ω → g →ₗ⁅ℂ⁆ End ℂ V} {ev : IntertwiningMap (ρ.comp e.i) τ}
  {γ : Ω' → g →ₗ⁅ℂ⁆ End ℂ W} {q : IntertwiningMap (π.comp e.i) τ'}

set_option maxHeartbeats 1900000 in
/-- A conjugate-linear identification of real parabolic actions induces
an identification on the real compact and infinitesimal actions.

Blueprint: harish_chandra.conjugate_families
-/
theorem IsCompactFamily.real_conjugate_equiv (h : IsCompactFamily P j r ν d σ ev)
    (h' : IsCompactFamily P j r η d' γ q) (z : Ω) (w : Ω')
    (M : Jacquet.CompactRealForm P.group Z) (hs : Q.group.Dense s)
    (he : ∀ a, ∃ k, M.a k = e.i (s a))
    (hu : ∀ k, ∀ X ∈ U, ∃ A ∈ Y, ∃ c : J → ℝ,
      P.adjoint (M.a k) X = j A + ∑ t, (c t : ℂ) • P.embedding (Z t))
    (hτ : Q.group.IsRational τ) (hτ' : Q.group.IsRational τ')
    (D : E ≃ₗ⋆[ℂ] F) (hd : ∀ a x, D (τ (s a) x) = τ' (s a) (D x))
    (hp : ∀ A ∈ Y, ∀ x, D (action r (ν z) (d z) A x) = action r (η w) (d' w) A (D x)) :
    ∃ S : V ≃ₗ⋆[ℂ] W, (∀ k v, S (ρ (M.a k) v) = π (M.a k) (S v)) ∧
      (∀ X ∈ U, ∀ v, S (σ z X v) = γ w X (S v)) ∧ ∀ v, q (S v) = D (ev v) := by
  have hv := h.compatible z
  have hw := h'.compatible w
  obtain ⟨S,hS,hq⟩ := real_compact_equivalence (ρ := ρ) (π := π) M.dense_points hs
    M.conjugate_points (regular_restriction e.i e.pull e.point) he hτ hτ' D hd
    ev.toLinearMap q.toLinearMap (compact_section hv e.i τ _ (ev.isIntertwining _ _))
    (compact_section hw e.i τ' _ (q.isIntertwining _ _)) h.separates h'.separates h.full h'.full
  refine ⟨S,hS,M.conjugate_infinitesimal hv hw S.toLinearMap hS q.toLinearMap h'.separates
    (Y := j '' Y) ?_ ?_,hq⟩
  · intro k X hx
    obtain ⟨A,hA,c,hc⟩ := hu k X hx
    exact ⟨j A,⟨A,hA,rfl⟩,c,hc⟩
  rintro _ ⟨A,hA,rfl⟩ v
  change q (S (σ z (j A) v)) = q (γ w (j A) (S v))
  change ∀ v, q (S v) = D (ev v) at hq
  rw [hq,h.parabolic,h'.parabolic,hq,hp A hA]

end Langlands.HarishChandra.Parabolic
