import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactConjugate
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactLiePaths
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactProbability

/-! # The compact group in the standard module arguments -/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

open HarishChandra.Jacquet MeasureTheory

variable {E H K J : Type*} {C : Type} [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [TopologicalSpace C] [ChartedSpace H C] [LieGroup I ∞ C]
  [BoundarylessManifold I C] [T2Space C] [CompactSpace C]
  [Group K] {G : ComplexAffineGroup K} {r : C →* K}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- The given compact form with Haar probability and the specified real directions.

Blueprint: unitary_shimura.compact_pair_real_form
-/
def IsCompactRealForm.analyticForm (h : IsCompactRealForm I G r)
    (Y : J → GroupLieAlgebra I C) (hy : Submodule.span ℝ (Set.range Y) = ⊤)
    (Z : J → G.Lie)
    (hd : ∀ j f, G.tangent (Z j) f = mfderiv I 𝓘(ℝ, ℂ) (fun k ↦ G.point (r k) f) 1 (Y j)) :
    CompactRealForm G Z := by
  letI : IsTopologicalGroup C := topologicalGroup_of_lieGroup I ∞
  letI : MeasurableSpace C := borel C
  letI : BorelSpace C := ⟨rfl⟩
  let hm := compact_probability C
  refine { L := C
           a := r
           injective := h.injective
           continuous := fun f ↦ (h.smooth f).continuous
           dense := ?_
           conjugate := ?_
           μ := hm.choose
           probability := hm.choose_spec.1
           positive := hm.choose_spec.2.1
           left := hm.choose_spec.2.2.1
           right := hm.choose_spec.2.2.2
           paths := h.compact_directions Y hy Z hd }
  · intro f g he
    exact h.dense fun k ↦ DFunLike.congr_fun he k
  intro f
  obtain ⟨g,hg⟩ := h.conjugate f
  exact ⟨g,ContinuousMap.ext hg⟩

section Pair

variable {EG HG U : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group U] [TopologicalSpace U] [ChartedSpace HG U] [LieGroup IG ∞ U]
  {i : C →* U} (A : ComplexifiedPair (IC := I) (IG := IG) i)
  (Y : J → GroupLieAlgebra I C) (hy : Submodule.span ℝ (Set.range Y) = ⊤)

/-- The compact form and arbitrary finite real spanning family of a complexified pair.

Blueprint: unitary_shimura.compact_pair_real_form
-/
def ComplexifiedPair.analyticForm :
    CompactRealForm A.pair.group (fun j ↦ A.lie (1 ⊗ₜ[ℝ] Y j)) :=
  A.compact.analyticForm Y hy _ (fun j ↦ A.tangent (Y j))

/-- The compact inclusion is unchanged.

Blueprint: unitary_shimura.compact_pair_real_form
-/
theorem ComplexifiedPair.analyticForm_apply (k : C) :
    (A.analyticForm Y hy).a k = A.r k := rfl

end Pair

end Langlands.RealCoveringGroups
