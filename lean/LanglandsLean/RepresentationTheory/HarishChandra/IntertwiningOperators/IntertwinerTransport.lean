import LanglandsLean.RepresentationTheory.HarishChandra.Modules.SimpleImage
import Mathlib.Analysis.Complex.Basic

/-! # Change of realization and scalar normalization of intertwining operators -/

noncomputable section

namespace Langlands.HarishChandra

variable {D V W Z V' W' Z' : Type*} [Monoid D]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
  {π : Representation ℂ D V} {π' : Representation ℂ D V'}
  {τ : Representation ℂ D W} {τ' : Representation ℂ D W'}
  {σ : Representation ℂ D Z} {σ' : Representation ℂ D Z'}
  (a : π.Equiv π') (b : τ.Equiv τ') (c : ℂ) (T : π.IntertwiningMap τ)

/-- The operator c b T a⁻¹ in the new source and target realizations.

Blueprint: harish_chandra.intertwiner_transport
-/
def transport : π'.IntertwiningMap τ' :=
  c • b.toIntertwiningMap.comp (T.comp a.symm.toIntertwiningMap)

/-- Evaluation of the transported operator on a vector.

Blueprint: harish_chandra.intertwiner_transport
-/
theorem transport_apply (x : V') : transport a b c T x = c • b (T (a.symm x)) := rfl

/-- Cancellation of the intermediate isomorphism.

Blueprint: harish_chandra.intertwiner_transport
-/
theorem transport_comp (d : τ.IntertwiningMap σ) (e : σ.Equiv σ') (u : ℂ) :
    (transport b e u d).comp (transport a b c T) =
      transport a e (u * c) (d.comp T) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  change u • e (d (b.symm (c • b (T (a.symm x))))) = (u * c) • e (d (T (a.symm x)))
  rw [map_smul, b.symm_apply_apply, map_smul, map_smul, smul_smul]

/-- Identical source and target transport preserve the identity map.

Blueprint: harish_chandra.intertwiner_transport
-/
theorem transport_id : transport a a 1 (Representation.IntertwiningMap.id π) =
    Representation.IntertwiningMap.id π' :=
  DFunLike.ext _ _ fun v ↦ (one_smul ℂ (a (a.symm v))).trans (a.apply_symm_apply v)

/-- Change of the range under a nonzero scalar and isomorphisms.

Blueprint: harish_chandra.intertwiner_transport
-/
theorem transport_range (hc : c ≠ 0) :
    Set.range (transport a b c T) = b '' Set.range T := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨c • a.symm v, rfl⟩, by rw [map_smul, map_smul, transport_apply]⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨a (c⁻¹ • v), by
      rw [transport_apply, a.symm_apply_apply, map_smul, map_smul, smul_inv_smul₀ hc]⟩

/-- The greatest proper kernel and the simple image are independent of
realization and of every regular nonzero scalar normalization.

Blueprint: harish_chandra.intertwiner_transport
-/
theorem transport_greatest (hc : c ≠ 0)
    (hk : IsGreatest {S : Subrepresentation π | S ≠ ⊤} (T.ker _ _)) :
    IsGreatest {S : Subrepresentation π' | S ≠ ⊤} ((transport a b c T).ker _ _) ∧
      ((transport a b c T).range _ _).toRepresentation.IsIrreducible := by
  have he (v : V) : transport a b c T (a v) = c • b (T v) := by
    rw [transport_apply, a.symm_apply_apply]
  suffices h : IsGreatest {S : Subrepresentation π' | S ≠ ⊤} ((transport a b c T).ker _ _) from
    ⟨h, irreducible_range _ h⟩
  constructor
  · intro ht
    apply hk.1
    refine top_unique fun v _ ↦ ?_
    have hv : transport a b c T (a v) = 0 :=
      (show a v ∈ (transport a b c T).ker _ _ from ht.symm ▸ Submodule.mem_top)
    rw [he, smul_eq_zero, or_iff_right hc] at hv
    exact b.injective (hv.trans (map_zero b).symm)
  intro S hs
  let R : Subrepresentation π :=
    ⟨S.toSubmodule.comap a.toLinearMap, fun d v hv ↦ by
      change a.toIntertwiningMap (π d v) ∈ S
      rw [Representation.IntertwiningMap.isIntertwining]
      exact S.apply_mem_toSubmodule d hv⟩
  have hr : R ≠ ⊤ := by
    intro ht
    apply hs
    refine top_unique fun w _ ↦ ?_
    obtain ⟨v, rfl⟩ := a.surjective w
    exact (show v ∈ R from ht.symm ▸ Submodule.mem_top)
  intro w hw
  obtain ⟨v, rfl⟩ := a.surjective w
  have hv : T v = 0 := hk.2 hr (show v ∈ R from hw)
  change transport a b c T (a v) = 0
  rw [he, hv, map_zero, smul_zero]

end Langlands.HarishChandra
