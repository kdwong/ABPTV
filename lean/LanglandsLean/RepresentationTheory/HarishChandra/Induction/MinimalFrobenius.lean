import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitLevi
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactDefect
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LeviCoinvariants

/-! # Minimal parabolic reciprocity for ordinary equations -/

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
  [HasCentralRadical ℂ m] [HasCentralRadical ℂ g] [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ M.group.Lie]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1400000 in
/-- A compact quotient with the specified ordinary equations gives a
nonzero map to the corresponding minimal principal series.

Blueprint: harish_chandra.minimal_frobenius
-/
theorem Splitting.minimal_frobenius
    (hM : IsSplitLevi M Y)
    (hi : ∀ X, A.r X = 0 → ∃ U, i U = A.j X)
    (ht : ∀ X, A.r X = 0 → halfTrace A.r X = 0)
    (hV : IsGKModule P ρ σ) (hτ : IsGKModule M τ d)
    (hd : ∀ y, d (Y y) = 0)
    (h : IsCompactFamily P A.j A.r ν (fun _ ↦ d) γ q)
    (z : Ω) (hν : ∀ X, ν z (M.embedding X) = 0)
    (f : IntertwiningMap (ρ.comp e.i) τ) (hf : f ≠ 0)
    (hu : ∀ X v, f (σ (i X) v) = 0)
    (hy : ∀ y v, f (σ (e.b (Y y)) v) =
      (ν z (Y y) + halfTrace A.r (A.t (Y y))) • f v) :
    ∃ T : Hom ρ σ κ (γ z), T ≠ 0 ∧ ∀ v, q (T v) = f v := by
  have he (X : p) (v : V) : f (σ (A.j X) v) = action A.r (ν z) d X (f v) := by
    obtain ⟨Z,y,hX⟩ := hM.sum (A.r X)
    let X₀ := X - (A.t (M.embedding Z) + A.t (Y y))
    have h₀ : A.r X₀ = 0 := by
      dsimp only [X₀]
      rw [map_sub,map_add,A.rt,A.rt,hX,sub_self]
    obtain ⟨U,hU⟩ := hi X₀ h₀
    have hc : f (σ (e.b (M.embedding Z)) v) = d (M.embedding Z) (f v) :=
      compact_differential_map (e.restrict hV) hτ f Z v
    have hv : f (σ (A.j X₀) v) = 0 := by rw [← hU,hu]
    have hW : X₀ + (A.t (M.embedding Z) + A.t (Y y)) = X := sub_add_cancel _ _
    change f (σ (A.j X) v) = d (A.r X) (f v) + (ν z (A.r X) + halfTrace A.r X) • f v
    rw [hX,← hW]
    simp only [map_add,A.jt,LinearMap.add_apply,hv,hc,hy,hd,
      hν,ht X₀ h₀,A.halfTrace_compact,zero_add,add_zero]
  obtain ⟨T,hT,_⟩ := compact_frobenius A.j A.r (ν z) d A.sum hV (h.compatible z)
    q (h.parabolic z) h.separates h.full f he
  refine ⟨T,fun h0 ↦ hf ?_,hT⟩
  refine DFunLike.ext _ _ fun v ↦ ?_
  rw [← hT,h0]
  exact map_zero _

end Langlands.HarishChandra.Parabolic
