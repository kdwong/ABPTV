import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPullback
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.IntertwinerTransport

/-! # Transport of the pullback criterion -/

noncomputable section

open Representation

namespace Langlands.HarishChandra.Jacquet

variable {D V W V' W' : Type*} [Monoid D]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {π : Representation ℂ D V} {π' : Representation ℂ D V'}
  {τ : Representation ℂ D W} {τ' : Representation ℂ D W'}
  {N : Set D} {u : D} {χ c : ℂ} (T : π.IntertwiningMap τ)

/-- The transpose of a surjection is injective.

Blueprint: harish_chandra.eigenform_transport
-/
theorem pullback_of_surjective (h : Function.Surjective T) :
    Set.InjOn T.toLinearMap.dualMap (eigenforms τ N u χ : Set _) := by
  intro f _ g _ he
  ext w
  obtain ⟨v,rfl⟩ := h w
  exact LinearMap.congr_fun he v

/-- A nonzero scalar does not affect injectivity.

Blueprint: harish_chandra.eigenform_transport
-/
theorem pullback_smul (hc : c ≠ 0)
    (hT : Set.InjOn T.toLinearMap.dualMap (eigenforms τ N u χ : Set _)) :
    Set.InjOn (c • T).toLinearMap.dualMap (eigenforms τ N u χ : Set _) := by
  intro f hf g hg he
  apply hT hf hg
  ext v
  have h : f (c • T v) = g (c • T v) := LinearMap.congr_fun he v
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  exact mul_left_cancel₀ hc h

/-- Pullback is compatible with arbitrary changes of realization.

Blueprint: harish_chandra.eigenform_transport
-/
theorem pullback_transport (a : π.Equiv π') (b : τ.Equiv τ') (hc : c ≠ 0)
    (hT : Set.InjOn T.toLinearMap.dualMap (eigenforms τ N u χ : Set _)) :
    Set.InjOn (transport a b c T).toLinearMap.dualMap (eigenforms τ' N u χ : Set _) :=
  pullback_smul _ hc (pullback_comp _ b.toIntertwiningMap
    (pullback_comp a.symm.toIntertwiningMap T
      (pullback_of_surjective _ a.symm.surjective) hT)
    (pullback_of_surjective _ b.surjective))

end Langlands.HarishChandra.Jacquet
