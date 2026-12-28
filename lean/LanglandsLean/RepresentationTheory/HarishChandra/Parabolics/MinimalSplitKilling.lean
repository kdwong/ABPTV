import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Families.SplitFamily
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling

/-! # The Killing form of the split summand of the minimal Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C g m I : Type*} [Group K] [Group C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e : PairEmbedding M P} {Y : I → m}

set_option quotPrecheck false
local notation "S₀" => Submodule.span ℂ (Set.range Y)

/-- The given split elements already exhaust their complex span.

Blueprint: harish_chandra.minimal_split_killing
-/
theorem split_span_value (h : IsSplitLevi M Y) (z : S₀) : ∃ y, z.val = Y y := by
  obtain ⟨p,hp,hy⟩ := h.projection
  have hk : S₀ ≤ LinearMap.ker p :=
    Submodule.span_le.mpr (by rintro _ ⟨y,rfl⟩; exact hy y)
  obtain ⟨Z,y,he⟩ := h.sum z.val
  have hz : p z.val = 0 := hk z.property
  rw [he,map_add,hp,hy,add_zero] at hz
  exact ⟨y,by rw [he,hz,map_zero,zero_add]⟩

/-- The inclusion of the split summand is the deformation of the minimal Levi.

Blueprint: harish_chandra.minimal_split_killing
-/
theorem minimal_split_family (h : IsSplitLevi M Y)
    (hk : ∀ y Z, killingForm ℂ g (e.b (Y y)) (P.embedding Z) = 0) :
    IsSplitFamily e (S₀).subtype := by
  constructor
  · intro z X
    obtain ⟨y,hy⟩ := split_span_value h z
    rw [Submodule.subtype_apply,hy,h.central]
  · intro z k
    obtain ⟨y,hy⟩ := split_span_value h z
    rw [Submodule.subtype_apply,hy,h.fixed]
  intro z Z
  obtain ⟨y,hy⟩ := split_span_value h z
  rw [Submodule.subtype_apply,hy,hk]

set_option maxHeartbeats 1400000 in
/-- Nondegeneracy follows from the Iwasawa sum, the grading and derived separation.

Blueprint: harish_chandra.minimal_split_killing
-/
theorem minimal_split_separation [HasCentralRadical ℂ g] {p : Type*}
    [LieRing p] [LieAlgebra ℂ p] (A : Splitting e p) (h : IsSplitLevi M Y)
    (hk : ∀ y Z, killingForm ℂ g (e.b (Y y)) (P.embedding Z) = 0)
    (hd : ∀ y, e.b (Y y) ∈ derivedSeries ℂ g 1)
    (hg : ∃ y, ∀ X, A.r X = 0 → ∃ T, ⁅A.t (Y y),T⁆ = X)
    (z : S₀) (hz : ∀ y, killingForm ℂ g (e.b z.val) (e.b (Y y)) = 0) : z = 0 := by
  have := P.finite
  obtain ⟨x,hx⟩ := split_span_value h z
  obtain ⟨y,hy⟩ := hg
  have hf (X : p) : killingForm ℂ g (e.b z.val) (A.j X) = 0 := by
    obtain ⟨T,ht⟩ := hy (X - A.t (A.r X)) (by rw [map_sub,A.rt,sub_self])
    have hb : killingForm ℂ g (e.b z.val) (A.j (X - A.t (A.r X))) = 0 := by
      rw [← ht,A.j.map_lie,A.jt,killingForm,← LieModule.traceForm_apply_lie_apply,
        ← e.b.map_lie,hx,h.central,map_zero,map_zero,LinearMap.zero_apply]
    obtain ⟨U,w,hw⟩ := h.sum (A.r X)
    rw [map_sub,A.jt,map_sub,hw,map_add,← e.compatible,map_add,hz,hx,hk,
      add_zero,sub_zero] at hb
    rwa [hx]
  refine Subtype.ext (e.faithful ?_)
  change e.b z.val = e.b 0
  rw [map_zero]
  apply Osborne.derived_separation _ (hx.symm ▸ hd x)
  intro X
  obtain ⟨T,Z,rfl⟩ := A.sum X
  rw [killingForm,LieModule.traceForm_comm]
  change killingForm ℂ g (e.b z.val) (A.j T + P.embedding Z) = 0
  rw [map_add,hf,hx,hk,add_zero]

end Langlands.HarishChandra.Parabolic
