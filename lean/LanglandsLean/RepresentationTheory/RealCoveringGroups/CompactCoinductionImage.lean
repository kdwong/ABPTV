import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness

/-! # The image of an induced map on the compact realization -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {EC HC EK HK C K V W : Type*}
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC}
  [Group C] [TopologicalSpace C] [ChartedSpace HC C] [IsTopologicalGroup C]
  [T2Space C] [CompactSpace C]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable (i : C →* K)

local notation "F" r => smoothLocallyFinitePart IK (coind i r)
local notation "J" f => smoothLocallyFinitePartMap IK (coindMap i f)

set_option backward.isDefEq.respectTransparency false in
/-- The range of the compact induced map is the induced space of its
coefficient range, with the same pointwise inclusion.

Blueprint: unitary_shimura.compact_coinduction_image
-/
theorem exists_equiv_smoothLocallyFinitePartMap_coind_range
    (hi : ContMDiff IC IK ∞ i) {ρ : Representation ℂ C V} {τ : Representation ℂ C W}
    (hρ : IsSmoothLocallyFinite (I := IC) ρ) (q : ρ.IntertwiningMap τ) :
    ∃ e : Representation.Equiv (F q.range.toRepresentation).toRepresentation
        (J q).range.toRepresentation,
      ∀ (f : (F q.range.toRepresentation).toSubmodule) (k : K),
        (e f).val.val.val k = (f.val.val k).val := by
  let q' : ρ.IntertwiningMap q.range.toRepresentation :=
    ⟨q.toLinearMap.rangeRestrict, fun c ↦ LinearMap.ext fun v ↦
      Subtype.ext (q.isIntertwining ρ τ c v)⟩
  let j : q.range.toRepresentation.IntertwiningMap τ :=
    ⟨q.range.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  have hq' : Function.Surjective q' := by
    intro w
    obtain ⟨v, hv⟩ := w.property
    exact ⟨v, Subtype.ext hv⟩
  have hQ' : Function.Surjective (J q') :=
    smoothLocallyFinitePartMap_coind_surjective i hi hρ q' hq'
  have hfac (f : (F ρ).toSubmodule) : (J j) ((J q') f) = (J q) f := rfl
  let a : (F q.range.toRepresentation).toRepresentation.IntertwiningMap
      (J q).range.toRepresentation :=
    ⟨(J j).toLinearMap.codRestrict _ (fun f ↦ by
      obtain ⟨g, rfl⟩ := hQ' f
      exact ⟨g, (hfac g).symm⟩), fun k ↦ LinearMap.ext fun f ↦
        Subtype.ext ((J j).isIntertwining _ _ k f)⟩
  have ha : Function.Bijective a := by
    constructor
    · intro f g h
      have h' : (J j) f = (J j) g := congrArg Subtype.val h
      apply Subtype.ext
      apply Subtype.ext
      funext k
      exact Subtype.ext
        (congrArg (fun v : (F τ).toSubmodule ↦ v.val.val k) h')
    · intro f
      obtain ⟨g, hg⟩ := f.property
      exact ⟨(J q') g, Subtype.ext ((hfac g).trans hg)⟩
  exact ⟨a.ofBijective ha, fun _ _ ↦ rfl⟩

end Langlands.RealCoveringGroups
