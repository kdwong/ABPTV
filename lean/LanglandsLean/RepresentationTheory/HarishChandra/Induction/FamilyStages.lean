import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionStages

/-! # Induction in stages with fixed compact evaluations -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive

variable {Ω K H C g p q b l m E : Type*} [Group K] [Group H] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup E] [Module ℂ E]
  [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  [LieRing b] [LieAlgebra ℂ b] [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {i : H →* K} {n : C →* H}
  {j : q →ₗ⁅ℂ⁆ g} {y : b →ₗ⁅ℂ⁆ l}
  {c : p →ₗ⁅ℂ⁆ q} {s : p →ₗ⁅ℂ⁆ b} {r : q →ₗ⁅ℂ⁆ l} {z : b →ₗ⁅ℂ⁆ m}
  {η : Ω → LieCharacter ℂ l} {ν μ : Ω → LieCharacter ℂ m}
  {τ : Representation ℂ C E} {d : Ω → m →ₗ⁅ℂ⁆ Module.End ℂ E}
  {V U W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ K V} {ρ : Representation ℂ H U} {κ : Representation ℂ K W}
  {σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {δ : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ U}
  {γ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ W}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

/-- The outer evaluation on the direct realization is independent of the parameter.

Blueprint: harish_chandra.family_stages
-/
theorem IsCompactFamily.stages [Module.Finite ℂ (z.comp s).ker]
    {a : IntertwiningMap (π.comp i) ρ} {u : IntertwiningMap (ρ.comp n) τ}
    {t : IntertwiningMap (κ.comp (i.comp n)) τ}
    (h : IsCompactFamily P (j.comp c) (z.comp s) μ d γ t)
    (h₁ : IsCompactFamily P j r η δ σ a) (h₂ : IsCompactFamily Q y z ν d δ u)
    (x : Ω) (hc : Function.Injective c)
    (e : (r.ker × z.ker) ≃ₗ[ℂ] (z.comp s).ker)
    (he : ∀ w, c (e (w,0)).val = w.val) (hs : ∀ w v, s (e (w,v)).val = v.val)
    (hr : ∀ A, r (c A) = y (s A))
    (hμ : ∀ o A, μ o (z (s A)) = η o (r (c A)) + ν o (z (s A)))
    (hg : ∀ A, ∃ X Z, A = j (c X) + P.embedding Z)
    (hi : ∀ f, P.group.Regular f → Q.group.Regular (f ∘ i)) :
    ∃ v : IntertwiningMap (κ.comp i) ρ, IsCompactFamily P j r η δ γ v ∧ ∀ w, u (v w) = t w := by
  have aux (o : Ω) : ∃ T : Hom κ (γ o) π (σ o),
      Function.Bijective T ∧ ∀ w, u (a (T w)) = t w := by
    obtain ⟨F,hF⟩ := h.equiv hg o
    obtain ⟨D,hD,_⟩ := induction_stages P i n j y c s r z (η o) (ν o) (μ o) τ (d o) (δ o)
      hc e he hs hr (hμ o) hg Q.group hi (h₁.compatible o) a u (h₁.parabolic o) (h₂.parabolic o)
      h₁.separates h₂.separates h₁.full h₂.full
    refine ⟨D.symm.toIntertwiningMap.comp F.toIntertwiningMap,
      D.symm.bijective.comp F.bijective,fun w ↦ ?_⟩
    change u (a (D.symm (F w))) = t w
    rw [← hD,D.apply_symm_apply,hF]
  choose T ht hT using aux
  have hk (o) (k : K) (w) : T o (κ k w) = π k (T o w) := (Hom.group _).isIntertwining _ _ k w
  have eq (o) (w) : T x w = T o w := by
    apply sub_eq_zero.mp
    refine separation_stages i n a u h₂.separates h₁.separates _ fun k ↦ ?_
    rw [map_sub,← hk,← hk,map_sub,map_sub,hT,hT,sub_self]
  let v : IntertwiningMap (κ.comp i) ρ :=
    ⟨a.toLinearMap.comp (T x).toLinearMap,fun k ↦ LinearMap.ext fun w ↦
      (congrArg a (hk x (i k) w)).trans (a.isIntertwining _ _ k (T x w))⟩
  refine ⟨v,⟨h.compatible,?_,?_,?_⟩,hT x⟩
  · intro o Y w
    change a (T x (γ o (j Y) w)) = action r (η o) (δ o) Y (a (T x w))
    rw [eq o,eq o,Hom.lie,h₁.parabolic]
  · intro w hw
    apply (ht x).1
    rw [map_zero]
    exact h₁.separates _ fun k ↦ by rw [← hk]; exact hw k
  · intro f hf
    obtain ⟨w,hw⟩ := h₁.full f hf
    obtain ⟨w',rfl⟩ := (ht x).2 w
    exact ⟨w',fun k ↦ (congrArg a (hk x k w')).trans (hw k)⟩

end Langlands.HarishChandra.Parabolic
