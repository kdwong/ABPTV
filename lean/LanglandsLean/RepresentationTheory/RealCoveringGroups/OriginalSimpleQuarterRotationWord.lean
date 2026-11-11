import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleReflectionPermutations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedPositiveChamber
import Mathlib.Tactic

/-!
# The original chamber correction is a product of simple quarter rotations

Finite descent on negative positive-root values gives a list of the
specified original simple roots. Their actual original compact quarter
rotations lift that list, with the precise full-Cartan reflection formula.
The resulting compact normalizer lies in the original identity component.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local instance originalQuarterWordRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance originalQuarterWordFiniteDimensional
    {EE E : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
    [FiniteDimensional ℝ EE] [Group E] [TopologicalSpace E] [ChartedSpace EE E] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, EE) E) :=
  inferInstanceAs (FiniteDimensional ℝ EE)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10000000 in
/-- The positive-chamber correction is a literal finite product of the
original simple-root quarter rotations. Its exact full-Cartan action is
the corresponding product of the same original coroot reflections.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_simple_quarter_rotation_positive_word
    {EG EK G : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    [ChartedSpace EK (cartanFixedSubgroup θ)]
    [LieGroup 𝓘(ℝ, EK) ∞ (cartanFixedSubgroup θ)]
    {n : ℕ} (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ g, (R (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((R g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (ha : ∀ X : a, mulAutDifferential θ hs hi
      (X : GroupLieAlgebra 𝓘(ℝ, EG) G) = -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (hab : ∀ X Y : a,
      ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG) G), (Y : GroupLieAlgebra 𝓘(ℝ, EG) G)⁆ = 0)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → cartanFixedSubgroup θ)
    (hφ : ∀ i : a.root, IsNormalizedRootHom
      (IG := 𝓘(ℝ, EG)) (IC := 𝓘(ℝ, EK)) a (cartanFixedSubgroup θ).subtype
        θ hs hi i (φ i))
    (hrot : ∀ i, IsNormalizedRootRotation
      (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
        (cartanFixedSubgroup θ).subtype (φ i) (rot i))
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f i))
    (hdf : ∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f i) 1 X = φ i (sl2TangentLieEquiv X))
    (H₀ : a) (hreg₀ : ∀ α : a.root, α.1 H₀ ≠ 0)
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0) :
    ∃ Δ : Finset a.root,
      (∀ α : a.root, α ∈ Δ ↔ IsAddIndecomposable
        (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ)) {β : a.root | 0 < β.1 H₀} α) ∧
      ∃ (word : List {α : a.root // α ∈ Δ}) (u : cartanFixedSubgroup θ),
        u = word.foldr (fun α v ↦ rot α.1 (Real.pi / 2) * v) 1 ∧
        u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
        ∃ hmap : a.map (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).toLieHom = a,
          (∀ X : a,
            ((LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).ofSubalgebras a a hmap) X =
              word.foldr (fun α Y ↦ Y - α.1.1 Y •
                (⟨φ α.1 sl2H, (hφ α.1).2.2.1⟩ : a)) X) ∧
          ∀ β : a.root, 0 < β.1 H₀ → 0 < β.1
            (((LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).ofSubalgebras a a hmap) H) := by
  classical
  let I := 𝓘(ℝ, EG)
  let L := GroupLieAlgebra I G
  let K := cartanFixedSubgroup θ
  let N := realLieSubalgebraNormalizer a
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  obtain ⟨Δ, s, p, hsimple, hsub, hp, hpair, hself, hother, hpositive, hs⟩ :=
    exists_original_simple_reflection_permutation_data a (mulAutDifferential θ hs hi) ha
      φ (fun α ↦ (hφ α).2.1) (fun α ↦ (hφ α).2.2.1)
      (fun α ↦ (hφ α).2.2.2.1) (fun α ↦ (hφ α).2.2.2.2.2) H₀ hreg₀
  obtain ⟨word, hword⟩ := exists_simple_reflection_word_positive
    (fun α : a.root ↦ (α.1 : a →ₗ[ℝ] ℝ))
    (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H₀)) Δ hsub
    s p hp hpair hself hother hpositive H hreg
  let r := fun α : {α : a.root // α ∈ Δ} ↦ rot α.1 (Real.pi / 2)
  let u := fun w : List {α : a.root // α ∈ Δ} ↦
    w.foldr (fun α v ↦ r α * v) (1 : K)
  have hrpoint (α : {α : a.root // α ∈ Δ}) (X : a) :
      LieGroups.lieAdjoint (I := I) (r α : G) (X : L) = (s α X : L) := by
    rw [hs]
    exact normalizedQuarterRotation_lieAdjoint_cartan_of_faithful R hR hRi ha
      (hφ α.1) (hrot α.1) (f α.1) (hf α.1) (hdf α.1) X
  have hrN (α : {α : a.root // α ∈ Δ}) : (r α : G) ∈ N := by
    apply (mem_realLieSubalgebraNormalizer_iff a (r α : G)).mpr
    intro X
    rw [hrpoint]
    exact (s α X).property
  have hr₀ (α : {α : a.root // α ∈ Δ}) :
      r α ∈ Subgroup.connectedComponentOfOne K := by
    have ht : Real.pi / 2 ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    have h := (hrot α.1).1.continuous.mapsTo_connectedComponent (0 : ℝ) ht
    change rot α.1 (Real.pi / 2) ∈ connectedComponent (1 : K)
    simpa only [(hrot α.1).2.1] using h
  have huN (w : List {α : a.root // α ∈ Δ}) : (u w : G) ∈ N := by
    induction w with
    | nil => exact N.one_mem
    | cons α w hw => exact N.mul_mem (hrN α) hw
  have hu₀ (w : List {α : a.root // α ∈ Δ}) :
      u w ∈ Subgroup.connectedComponentOfOne K := by
    induction w with
    | nil => exact (Subgroup.connectedComponentOfOne K).one_mem
    | cons α w hw => exact (Subgroup.connectedComponentOfOne K).mul_mem (hr₀ α) hw
  have hpoint (w : List {α : a.root // α ∈ Δ}) (X : a) :
      LieGroups.lieAdjoint (I := I) (u w : G) (X : L) =
        ((w.foldr (fun α (Y : a) ↦ s α Y) X : a) : L) := by
    induction w with
    | nil => simp only [u, List.foldr_nil, Subgroup.coe_one, LieGroups.lieAdjoint_one,
        ContinuousLinearMap.id_apply]
    | cons α w hw =>
      change LieGroups.lieAdjoint (I := I) ((r α : G) * (u w : G)) (X : L) = _
      rw [LieGroups.lieAdjoint_mul]
      change LieGroups.lieAdjoint (I := I) (r α : G)
        (LieGroups.lieAdjoint (I := I) (u w : G) (X : L)) = _
      rw [hw, hrpoint]
      rfl
  have hmap : a.map (LieGroups.lieAdjointEquiv (I := I) (u word : G)).toLieHom = a :=
    huN word
  have hcartan (X : a) :
      ((LieGroups.lieAdjointEquiv (I := I) (u word : G)).ofSubalgebras a a hmap) X =
        word.foldr (fun α Y ↦ s α Y) X := Subtype.ext (hpoint word X)
  refine ⟨Δ, hsimple, word, u word, rfl, hu₀ word, hmap, ?_, ?_⟩
  · intro X
    rw [hcartan]
    have heq : (fun (α : {α : a.root // α ∈ Δ}) (Y : a) ↦ s α Y) =
        (fun α Y ↦ Y - α.1.1 Y • (⟨φ α.1 sl2H, (hφ α.1).2.2.1⟩ : a)) :=
      funext fun α ↦ funext fun Y ↦ hs α Y
    rw [heq]
  · intro β hβ
    rw [hcartan]
    exact hword β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩)

end Langlands.RealCoveringGroups
