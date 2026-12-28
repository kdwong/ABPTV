import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.CompactDifferentiation
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteQuotientSpectrum

/-! # Slopes on compact elements -/

noncomputable section

open Langlands.RealCoveringGroups Module Polynomial

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V K : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V}

/-- The weight of a fixed compact element cannot have nonzero slope
on an uncountable set of parameters.

Blueprint: harish_chandra.compact_slope
-/
theorem compact_slope (h : ∀ z, IsGKModule P ρ (σ z))
    {S : Set V} (hs : S.Countable) (he : Submodule.span ℂ S = ⊤)
    {D : Set ℂ} (hD : ¬D.Countable) (f : D → Dual ℂ V) (hf : ∀ z, f z ≠ 0)
    (X : P.group.Lie) (c b : ℂ)
    (hx : ∀ z v, f z (σ z.val (P.embedding X) v) = (c + z.val * b) • f z v) : b = 0 := by
  classical
  by_contra hb
  have hi : Function.Injective (fun z : D ↦ c + z.val * b) :=
    fun z w h ↦ Subtype.ext (mul_right_cancel₀ hb (add_left_cancel h))
  have h₁ (v) : {z : D | f z v ≠ 0}.Countable := by
    obtain ⟨U,hv,hU⟩ := (h 0).1.1 v
    let A := compactDifferential (Casimir.finite_rational (h 0).1 U) X
    let p := A.charpoly
    refine ((p.roots.toFinset.finite_toSet.preimage hi.injOn).subset ?_).countable
    intro z hz
    let e := (f z).comp U.toSubmodule.subtype
    have hA (w : U.toSubmodule) : e (A w) = (c + z.val * b) • e w := by
      change f z (A w).val = (c + z.val * b) • f z w.val
      rw [show (A w).val = σ 0 (P.embedding X) w.val from
        Casimir.restricted_differential (h 0) U X w,
        P.group.differential_unique ((h 0).2.2 X) ((h z.val).2.2 X),hx]
    have ha := polynomial_weight hA p (⟨v,hv⟩ : U.toSubmodule)
    rw [show aeval A p = 0 from A.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at ha
    change c + z.val * b ∈ p.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots (show p ≠ 0 from A.charpoly_monic.ne_zero)]
    exact (smul_eq_zero.mp ha.symm).resolve_right hz
  apply hD
  apply Set.countable_coe_iff.mp
  apply Set.countable_univ_iff.mp
  refine (hs.biUnion (fun v _ ↦ h₁ v)).mono ?_
  intro z _
  by_contra hn
  apply hf z
  refine LinearMap.ext fun v ↦ LinearMap.eqOn_span (s := S) ?_
    (he.symm ▸ (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top))
  intro w hw
  exact Classical.byContradiction fun hne ↦ hn (Set.mem_iUnion.mpr
    ⟨w,Set.mem_iUnion.mpr ⟨hw,hne⟩⟩)

end Langlands.HarishChandra.Jacquet
