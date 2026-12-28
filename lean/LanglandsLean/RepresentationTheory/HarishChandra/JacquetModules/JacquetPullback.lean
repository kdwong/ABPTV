import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEigenforms

/-! # Pullback of ordinary eigenforms -/

noncomputable section

open Module Representation

namespace Langlands.HarishChandra.Jacquet

variable {Γ V W Z : Type*} [Monoid Γ]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ Γ V} {σ : Representation ℂ Γ W} {τ : Representation ℂ Γ Z}
  {N : Set Γ} {a : Γ} {χ : ℂ}
  (T : π.IntertwiningMap σ)

/-- Pullback preserves the ordinary eigenform equations.

Blueprint: harish_chandra.jacquet_pullback
-/
theorem pullback_mem {f : Dual ℂ W} (h : f ∈ eigenforms σ N a χ) :
    T.toLinearMap.dualMap f ∈ eigenforms π N a χ := by
  obtain ⟨hn,ha⟩ := mem_eigenforms.mp h
  apply mem_eigenforms.mpr
  constructor
  · intro n hu v
    change f (T (π n v)) = 0
    rw [T.isIntertwining, hn n hu]
  · intro v
    change f (T (π a v)) = χ • f (T v)
    rw [T.isIntertwining, ha]

/-- Pullback is injective in the absence of this exponent in the cokernel.

Blueprint: harish_chandra.jacquet_pullback
-/
theorem pullback_injective (q : σ.IntertwiningMap τ) (hq : Function.Surjective q)
    (hk : LinearMap.ker q.toLinearMap ≤ LinearMap.range T.toLinearMap)
    (hz : eigenforms τ N a χ = ⊥) :
    Set.InjOn T.toLinearMap.dualMap (eigenforms σ N a χ : Set _) := by
  intro f hf g hg h
  obtain ⟨s,hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  let u := (f - g).comp s
  have he (w : W) : u (q w) = (f - g) w := by
    have hk' : s (q w) - w ∈ LinearMap.ker q.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    obtain ⟨v,hv⟩ := hk hk'
    have ht : (f - g) (s (q w) - w) = 0 := by
      rw [← hv, LinearMap.sub_apply, sub_eq_zero]
      exact LinearMap.congr_fun h v
    rw [map_sub, sub_eq_zero] at ht
    exact ht
  obtain ⟨hn,ha⟩ := mem_eigenforms.mp ((eigenforms σ N a χ).sub_mem hf hg)
  have hu : u ∈ eigenforms τ N a χ := by
    apply mem_eigenforms.mpr
    constructor
    · intro n hu z
      obtain ⟨w,rfl⟩ := hq z
      rw [← q.isIntertwining, he, hn n hu]
    · intro z
      obtain ⟨w,rfl⟩ := hq z
      rw [← q.isIntertwining, he, he, ha]
  rw [hz,Submodule.mem_bot] at hu
  ext w
  have hw := (he w).symm
  rw [hu,LinearMap.zero_apply,LinearMap.sub_apply] at hw
  exact sub_eq_zero.mp hw

/-- Injectivity on the indicated eigenforms is preserved by composition.

Blueprint: harish_chandra.jacquet_pullback
-/
theorem pullback_comp (U : σ.IntertwiningMap τ)
    (hT : Set.InjOn T.toLinearMap.dualMap (eigenforms σ N a χ : Set _))
    (hU : Set.InjOn U.toLinearMap.dualMap (eigenforms τ N a χ : Set _)) :
    Set.InjOn (U.comp T).toLinearMap.dualMap (eigenforms τ N a χ : Set _) :=
  fun _ hf _ hg h ↦ hU hf hg (hT (pullback_mem U hf) (pullback_mem U hg) h)

/-- A nonzero eigenform suffices to detect the intertwiner.

Blueprint: harish_chandra.jacquet_pullback
-/
theorem ne_zero_of_pullback
    (hT : Set.InjOn T.toLinearMap.dualMap (eigenforms σ N a χ : Set _))
    (h : eigenforms σ N a χ ≠ ⊥) : T ≠ 0 := by
  obtain ⟨f,hf,hn⟩ := (Submodule.ne_bot_iff _).mp h
  intro he
  subst T
  apply hn
  apply hT hf (Submodule.zero_mem _)
  ext v
  exact map_zero f

end Langlands.HarishChandra.Jacquet
