import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.IntertwinerTransport

/-! # Transport of vanishing and nonvanishing -/

noncomputable section

namespace Langlands.HarishChandra

variable {D V W V' W' : Type*} [Monoid D]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

  {π : Representation ℂ D V} {π' : Representation ℂ D V'}
  {τ : Representation ℂ D W} {τ' : Representation ℂ D W'}
  (a : π.Equiv π') (b : τ.Equiv τ')

include a b

/-- Pull back the proper submodule and compose with the two isomorphisms.

Blueprint: harish_chandra.transport_vanishing
-/
theorem transport_vanishing
    (h : ∀ S : Subrepresentation π, S ≠ ⊤ →
      ∀ f : S.toRepresentation.IntertwiningMap τ, f = 0)
    (S : Subrepresentation π') (hs : S ≠ ⊤)
    (f : S.toRepresentation.IntertwiningMap τ') : f = 0 := by
  let U : Subrepresentation π :=
    ⟨S.toSubmodule.comap a.toLinearMap,fun d v hv ↦ by
      change a.toIntertwiningMap (π d v) ∈ S
      rw [Representation.IntertwiningMap.isIntertwining]
      exact S.apply_mem_toSubmodule d hv⟩
  have hu : U ≠ ⊤ := by
    intro he
    apply hs
    refine top_unique fun w _ ↦ ?_
    obtain ⟨v,rfl⟩ := a.surjective w
    exact (show v ∈ U from he.symm ▸ Submodule.mem_top)
  let u : U.toRepresentation.IntertwiningMap S.toRepresentation :=
    ⟨(a.toLinearMap.comp U.toSubmodule.subtype).codRestrict S.toSubmodule
      (fun v ↦ v.property),fun d ↦ LinearMap.ext fun v ↦
        Subtype.ext (a.toIntertwiningMap.isIntertwining _ _ d v.val)⟩
  have he := h U hu (b.symm.toIntertwiningMap.comp (f.comp u))
  refine DFunLike.ext _ _ fun w ↦ ?_
  have hw : a.symm w.val ∈ U := by
    change a (a.symm w.val) ∈ S.toSubmodule
    rw [a.apply_symm_apply]
    exact w.property
  let v : U.toSubmodule := ⟨_,hw⟩
  have hv : u v = w := Subtype.ext (a.apply_symm_apply _)
  have hh : b.symm (f (u v)) = 0 := DFunLike.congr_fun he v
  rw [hv] at hh
  exact b.symm.injective (hh.trans (map_zero b.symm).symm)

end Langlands.HarishChandra
