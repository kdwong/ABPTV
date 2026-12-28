import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.SubmoduleLieGeneration

/-! # Simultaneous weights on ordinary coinvariants of a submodule -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V u I : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u]
  {σ : u →ₗ⁅ℂ⁆ End ℂ V}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Prescribing one weight on the relative ordinary quotient suffices
to obtain a nonzero simultaneous eigenform with this weight.

Blueprint: harish_chandra.relative_joint
-/
theorem relative_joint (hg : IsFinitelyGeneratedLieAction σ)
    (A : I → End ℂ V) (hc : ∀ i j v, A i (A j v) = A j (A i v))
    (ha : ∀ y X, ∃ Y, ∀ v, A y (σ X v) - σ X (A y v) = σ Y v)
    (U : Submodule ℂ V) (hu : ∀ X, U ≤ U.comap (σ X)) (hs : ∀ y, U ≤ U.comap (A y))
    (x : I) (μ : ℂ) (f : Dual ℂ V) (hn : ∃ v ∈ U, f v ≠ 0)
    (hf : ∀ X, ∀ v ∈ U, f (σ X v) = 0) (he : ∀ v ∈ U, f (A x v) = μ • f v) :
    ∃ (a : I → ℂ) (g : Dual ℂ V), a x = μ ∧ (∃ v ∈ U, g v ≠ 0) ∧
      (∀ X, ∀ v ∈ U, g (σ X v) = 0) ∧ ∀ y, ∀ v ∈ U, g (A y v) = a y • g v := by
  obtain ⟨τ,hτ⟩ := lie_restriction U hu
  have hi (Y) (v : U) : U.subtype (τ Y v) = σ Y (U.subtype v) := hτ Y v
  let T := fun i ↦ (A i).restrict (hs i)
  have hT (i) (v : U) : U.subtype (T i v) = A i (U.subtype v) := rfl
  have ht (i j v) : T i (T j v) = T j (T i v) := Subtype.ext (hc i j v.val)
  have hl (y) : ∀ v ∈ power (Set.range τ) 1, T y v ∈ power (Set.range τ) 1 := by
    refine fun v hv ↦ stable _ ?_ _ hv
    rintro _ ⟨X,rfl⟩
    obtain ⟨Y,hY⟩ := ha y X
    have hY' : T y * τ X - τ X * T y = τ Y := by
      apply LinearMap.ext
      intro w
      apply U.subtype_injective
      rw [LinearMap.sub_apply,End.mul_apply,End.mul_apply,map_sub,hT,hi,hi,hT,hi,hY]
    rw [hY']
    exact Submodule.subset_span (Set.mem_range_self _)
  have hfin := finite_coinvariants _ (lie_generation_of_embedding hg U.subtype
    U.subtype_injective hi)
  let F := f.comp U.subtype
  have hn' : F ≠ 0 := by
    obtain ⟨v,hv,h₀⟩ := hn
    exact fun e ↦ h₀ (LinearMap.congr_fun e ⟨v,hv⟩)
  have hF : power (Set.range τ) 1 ≤ LinearMap.ker F := by
    refine power_le ?_
    rintro _ ⟨Y,rfl⟩ v _
    change f (U.subtype (τ Y v)) = 0
    rw [hi]
    exact hf Y v v.property
  obtain ⟨a,b,hb,hb',hχ,hx⟩ := common_eigenform T ht _ hl x hn'
    (fun _ hv ↦ hF hv) (fun v ↦ he v v.property)
  obtain ⟨g,hg⟩ := b.exists_extend
  have heq (v : U) : g (U.subtype v) = b v := LinearMap.congr_fun hg v
  refine ⟨a,g,hx,?_,?_,?_⟩
  · by_contra! hzero
    exact hb (LinearMap.ext fun v ↦ (heq v).symm.trans (hzero _ v.property))
  · intro Y v hv
    change g (σ Y (U.subtype ⟨v,hv⟩)) = 0
    rw [← hi,heq]
    exact hb' _ (apply_mem (Set.mem_range_self Y) (n := 0) (by rw [power]; trivial))
  · intro y v hv
    change g (U.subtype (T y ⟨v,hv⟩)) = a y • g (U.subtype ⟨v,hv⟩)
    rw [heq,heq,hχ]

end Langlands.HarishChandra.Jacquet
