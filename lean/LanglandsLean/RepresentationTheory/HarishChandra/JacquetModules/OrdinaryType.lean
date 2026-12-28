import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryWeight
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeviCoinvariants
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.PersistentType

/-! # Replacing an ordinary form by a map to a fixed compact type -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m V u I : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m] [LieRing u] [LieAlgebra ℂ u]
  [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {ρ : Representation ℂ K V} {σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {Z : I → g}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 950000 in
/-- A single irreducible compact quotient carries the ordinary
equations at uncountably many parameters.

Blueprint: harish_chandra.ordinary_type
-/
theorem ordinary_type (e : PairEmbedding M P) (h : ∀ z, IsGKModule P ρ (σ z))
    {S : Set V} (hS : S.Countable) (hV : Submodule.span ℂ S = ⊤)
    (hi : ∀ k X, ∃ W, P.adjoint (e.i k) (i X) = i W)
    (hZ : ∀ k y, P.adjoint (e.i k) (Z y) = Z y) (μ : ℂ → I → ℂ)
    (hD : ¬{z : ℂ | IsOrdinaryWeight (σ z) i Z (μ z)}.Countable) :
    ∃ (n : ℕ) (τ : Representation ℂ C (Fin n → ℂ)),
      M.group.IsRational τ ∧ τ.IsIrreducible ∧
      ¬{z : ℂ | ∃ p : IntertwiningMap (ρ.comp e.i) τ, p ≠ 0 ∧
        (∀ X v, p (σ z (i X) v) = 0) ∧ ∀ y v, p (σ z (Z y) v) = μ z y • p v}.Countable := by
  classical
  let D := {z : ℂ | IsOrdinaryWeight (σ z) i Z (μ z)}
  have hf (z) : ∃ f : Module.Dual ℂ V, z ∈ D → f ≠ 0 ∧
      (∀ X v, f (σ z (i X) v) = 0) ∧ ∀ y v, f (σ z (Z y) v) = μ z y • f v := by
    by_cases hz : z ∈ D
    · obtain ⟨f,hf⟩ := hz
      exact ⟨f,fun _ ↦ hf⟩
    exact ⟨0,fun h ↦ (hz h).elim⟩
  choose f hf using hf
  let U (z : ℂ) : Subrepresentation (ρ.comp e.i) :=
    ⟨⨅ k, LinearMap.ker ((f z).comp (ρ (e.i k))),fun k v hv ↦ by
      apply (Submodule.mem_iInf _).mpr
      intro a
      change f z (ρ (e.i a) (ρ (e.i k) v)) = 0
      have he : f z (ρ (e.i (a*k)) v) = 0 := (Submodule.mem_iInf _).mp hv (a*k)
      rw [map_mul,map_mul] at he
      exact he⟩
  have hU (z) (hz : z ∈ D) : U z ≠ ⊤ := by
    intro he
    apply (hf z hz).1
    refine LinearMap.ext fun v ↦ ?_
    have hv : v ∈ (U z).toSubmodule := by rw [he]; exact Submodule.mem_top
    have hx : f z (ρ (e.i 1) v) = 0 := (Submodule.mem_iInf _).mp hv 1
    rw [map_one,map_one,Module.End.one_apply] at hx
    exact hx
  obtain ⟨n,τ,hτ,hir,hd⟩ := persistent_type M.reductive (e.restrict (h 0)).1 hS hV hD U hU
  refine ⟨n,τ,hτ,hir,fun hc ↦ hd (hc.mono ?_)⟩
  rintro z ⟨hz,p,hp,hu⟩
  obtain ⟨_,h₁,h₂⟩ := hf z hz
  refine ⟨p,hp,?_,?_⟩
  · intro X v
    apply hu
    apply (Submodule.mem_iInf _).mpr
    intro k
    change f z (ρ (e.i k) (σ z (i X) v)) = 0
    obtain ⟨W,hw⟩ := hi k X
    rw [(h z).2.1,hw,h₁]
  intro y v
  rw [← map_smul,← sub_eq_zero,← map_sub]
  apply hu
  apply (Submodule.mem_iInf _).mpr
  intro k
  change f z (ρ (e.i k) (σ z (Z y) v - μ z y • v)) = 0
  rw [map_sub,map_smul,(h z).2.1,hZ,map_sub,map_smul,h₂,sub_self]

end Langlands.HarishChandra.Jacquet
