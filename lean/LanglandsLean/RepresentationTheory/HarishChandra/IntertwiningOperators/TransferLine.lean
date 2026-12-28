import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetComparison
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.IntertwinerTransport

/-! # Changing both realizations of a one-dimensional space of morphisms -/

noncomputable section

namespace Langlands.HarishChandra

variable {D V W V' W' : Type*} [Monoid D]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

  {π : Representation ℂ D V} {π' : Representation ℂ D V'}
  {τ : Representation ℂ D W} {τ' : Representation ℂ D W'}
  (a : π.Equiv π') (b : τ.Equiv τ')

include a b

/-- The conjugate of a map with least nonzero image has the same
property whenever the scalar used for normalization is nonzero.

Blueprint: harish_chandra.transfer_line
-/
theorem transport_least (c : ℂ) (hc : c ≠ 0) (T : π.IntertwiningMap τ)
    (ht : IsLeast {S : Subrepresentation τ | S ≠ ⊥} (T.range _ _)) :
    IsLeast {S : Subrepresentation τ' | S ≠ ⊥} ((transport a b c T).range _ _) := by
  constructor
  · intro he
    apply ht.1
    refine bot_unique fun w hw ↦ ?_
    have hr : b w ∈ Set.range (transport a b c T) := by
      rw [transport_range a b c T hc]
      exact ⟨w,hw,rfl⟩
    have hz : b w ∈ (transport a b c T).range _ _ := hr
    rw [he] at hz
    exact b.injective ((show b w = 0 from hz).trans (map_zero _).symm)
  intro S hs
  let E : Subrepresentation τ :=
    ⟨S.toSubmodule.comap b.toLinearMap,fun d v hv ↦ by
      change b.toIntertwiningMap (τ d v) ∈ S
      rw [Representation.IntertwiningMap.isIntertwining]
      exact S.apply_mem_toSubmodule d hv⟩
  have hE : E ≠ ⊥ := by
    intro he
    apply hs
    refine bot_unique fun w hw ↦ ?_
    obtain ⟨v,rfl⟩ := b.surjective w
    have hv : v ∈ E := hw
    rw [he] at hv
    exact (show b v = 0 by rw [show v = 0 from hv,map_zero])
  intro w hw
  have h : w ∈ Set.range (transport a b c T) := hw
  rw [transport_range a b c T hc] at h
  obtain ⟨v,hv,rfl⟩ := h
  exact ht.2 hE hv

/-- Every nonzero morphism in the new realizations has the greatest
proper kernel and hence simple image, and spans the space of morphisms.

Blueprint: harish_chandra.transfer_line
-/
theorem transfer_line (T : π.IntertwiningMap τ)
    (hk : IsGreatest {S : Subrepresentation π | S ≠ ⊤} (T.ker _ _))
    (hs : IsLeast {S : Subrepresentation τ | S ≠ ⊥} (T.range _ _))
    (hl : ∀ F : π.IntertwiningMap τ, ∃! c : ℂ, F = c • T)
    (U : π'.IntertwiningMap τ') (hn : U ≠ 0) :
    IsGreatest {S : Subrepresentation π' | S ≠ ⊤} (U.ker _ _) ∧
    IsLeast {S : Subrepresentation τ' | S ≠ ⊥} (U.range _ _) ∧
    (U.range _ _).toRepresentation.IsIrreducible ∧
    ∀ F : π'.IntertwiningMap τ', ∃! c : ℂ, F = c • U := by
  have h (F : π'.IntertwiningMap τ') : ∃ c : ℂ, F = transport a b c T := by
    obtain ⟨c,hc,_⟩ := hl (transport a.symm b.symm 1 F)
    refine ⟨c,DFunLike.ext _ _ fun v ↦ ?_⟩
    have hv := DFunLike.congr_fun hc (a.symm v)
    change (1 : ℂ) • b.symm (F (a (a.symm v))) = c • T (a.symm v) at hv
    rw [one_smul, a.apply_symm_apply] at hv
    rw [transport_apply,← map_smul,← hv,b.apply_symm_apply]
  obtain ⟨c,rfl⟩ := h U
  have hc : c ≠ 0 := fun he ↦ hn (by rw [transport,he,zero_smul])
  obtain ⟨hk',hi⟩ := transport_greatest a b c T hc hk
  refine ⟨hk',transport_least a b c hc T hs,hi,fun F ↦ ?_⟩
  obtain ⟨d,rfl⟩ := h F
  have he : transport a b d T = (d/c) • transport a b c T := by
    rw [transport,transport,smul_smul,div_mul_cancel₀ _ hc]
  exact ⟨d/c,he,fun _ hz ↦ smul_left_injective ℂ hn (hz.symm.trans he)⟩

end Langlands.HarishChandra
