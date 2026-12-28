import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryWeight
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # Ordinary forms from evaluation after a change of parabolic -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m p V W E u I Ω : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m] [LieRing p] [LieAlgebra ℂ p]
  [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m} {e : PairEmbedding M P}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {κ : Representation ℂ K W} {γ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ W}
  {τ : Representation ℂ C E} {d : m →ₗ⁅ℂ⁆ Module.End ℂ E}
  {q : IntertwiningMap (κ.comp e.i) τ}
  {i : u →ₗ⁅ℂ⁆ g} {Y : I → m} {ν : Ω → LieCharacter ℂ m}
  (A : Splitting e p)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 850000 in
/-- Composing with the chosen compact representative changes the
unnormalized weight by the target half trace.

Blueprint: harish_chandra.reflected_form
-/
theorem IsCompactFamily.reflected_form
    (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) γ q)
    (hV : IsGKModule P ρ σ) (hd : ∀ y, d (Y y) = 0)
    (k : K) (s : I → I)
    (hi : ∀ X, ∃ U, A.j U = P.adjoint k (i X) ∧ A.r U = 0)
    (ht : ∀ X, A.r X = 0 → halfTrace A.r X = 0)
    (hY : ∀ y, P.adjoint k (e.b (Y y)) = e.b (Y (s y)))
    (z : Ω) (T : Hom ρ σ κ (γ z)) (hT : T ≠ 0) :
    Jacquet.IsOrdinaryWeight σ i (fun y ↦ e.b (Y y))
      (fun y ↦ ν z (Y (s y)) + halfTrace A.r (A.t (Y (s y)))) := by
  have hex : ∃ v, q (T v) ≠ 0 := by
    by_contra! hn
    apply hT
    refine DFunLike.ext _ _ fun v ↦ h.separates (T v) fun a ↦ ?_
    rw [show κ a (T v) = T (ρ a v) from ((Hom.group T).isIntertwining _ _ a v).symm,hn]
  obtain ⟨v,hv⟩ := hex
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  let f := l.comp (q.toLinearMap.comp (T.toLinearMap.comp (ρ k)))
  have he (w) : f w = l (q (T (ρ k w))) := rfl
  refine ⟨f,?_,?_,?_⟩
  · intro h0
    have hw : ρ k (ρ k⁻¹ v) = v := by
      change (ρ k * ρ k⁻¹) v = v
      rw [← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
    apply hl
    rw [← show f (ρ k⁻¹ v) = l (q (T v)) from by rw [he,hw],h0,LinearMap.zero_apply]
  · intro X w
    obtain ⟨U,hU,h₀⟩ := hi X
    rw [he,hV.2.1,← hU,Hom.lie,h.parabolic]
    change l (d (A.r U) _ + (ν z (A.r U) + halfTrace A.r U) • _) = 0
    rw [h₀,ht U h₀,map_zero,map_zero,LinearMap.zero_apply,add_zero,zero_smul,add_zero,map_zero]
  intro y w
  rw [he,hV.2.1,hY,Hom.lie,← A.jt,h.parabolic,he]
  change l (d (A.r (A.t (Y (s y)))) _ + (ν z (A.r (A.t (Y (s y)))) +
    halfTrace A.r (A.t (Y (s y)))) • _) = _
  rw [A.rt,hd,LinearMap.zero_apply,zero_add,map_smul,LinearMap.id_apply]

end Langlands.HarishChandra.Parabolic
