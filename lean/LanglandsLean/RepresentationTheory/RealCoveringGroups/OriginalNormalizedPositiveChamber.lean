import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactPositiveTranslate
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedQuarterReflection

/-!
# Positive chamber comparison from the original normalized root family

The original faithful Cartan realization supplies its actual faithful
differential, original adjoint continuity and original root-matrix
transpose relations. The original prescribed compact rotation curves
put every actual quarter reflection in the original compact identity
component. All hypotheses of the compact trace argument are derived
from those same original normalized root data.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance originalNormalizedPositiveFiniteDimension
    {EG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [FiniteDimensional ℝ EG] [Group G] [TopologicalSpace G] [ChartedSpace EG G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

local instance originalNormalizedPositiveRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original normalized root family gives an original compact
identity-component normalizer element sending the original regular
Cartan direction to a direction positive on every selected root.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_compactIdentity_normalizer_positive_translate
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
    (positive : Finset a.root) (H₀ : a)
    (hpositive : ∀ i ∈ positive, 0 < i.1 H₀)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      ⁅(H : GroupLieAlgebra 𝓘(ℝ, EG) G), X⁆ = 0 ↔ X ∈ a) :
    ∃ u : cartanFixedSubgroup θ,
      u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      ∃ hmap : a.map (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).toLieHom = a,
        ∀ i ∈ positive, 0 < i.1
          (((LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).ofSubalgebras a a hmap) H) := by
  let I := 𝓘(ℝ, EG)
  let L := GroupLieAlgebra I G
  let K := cartanFixedSubgroup θ
  let K₀ := Subgroup.connectedComponentOfOne K
  let C := K₀.map K.subtype
  let Φ := {i : a.root // i ∈ positive}
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRi]; infer_instance
  have hRd : Function.Injective (LieGroups.homLieDifferential
      (I := I) (J := 𝓘(ℝ, M)) R) := injective_mfderiv_of_finite_ker R hR
  let D := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp
    (LieGroups.homLieHom R hR)
  have hD : Function.Injective D :=
    (LieGroups.unitsLieAlgebraEquiv (A := M)).injective.comp hRd
  have hAd := (continuous_lieAdjoint_and_hasDerivAt_of_injective_differential R hR hRd).1
  have hC : IsCompact (C : Set G) :=
    isClosed_connectedComponent.isCompact.image continuous_subtype_val
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hrot₀ (i : a.root) : rot i (Real.pi / 2) ∈ connectedComponent (1 : K) := by
    have ht : Real.pi / 2 ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial
    have h := (hrot i).1.continuous.mapsTo_connectedComponent (0 : ℝ) ht
    simpa only [(hrot i).2.1] using h
  let r (i : Φ) : C :=
    ⟨(rot i.1 (Real.pi / 2) : G), rot i.1 (Real.pi / 2), hrot₀ i.1, rfl⟩
  let α (i : Φ) : a →ₗ[ℝ] ℝ := i.1.1
  let E (i : Φ) : L := φ i.1 sl2E
  let F (i : Φ) : L := φ i.1 sl2F
  let Hα (i : Φ) : a := ⟨φ i.1 sl2H, (hφ i.1).2.2.1⟩
  have hE (i : Φ) : E i ≠ 0 := (sl2Hom_imageTriple (φ i.1) (hφ i.1).2.1).e_ne_zero
  have hEF (i : Φ) : ⁅E i, F i⁆ = (Hα i : L) := by
    change ⁅φ i.1 sl2E, φ i.1 sl2F⁆ = φ i.1 sl2H
    rw [← (φ i.1).map_lie, sl2_isSl2Triple.lie_e_f]
  have htranspose (i : Φ) : D (F i) = (D (E i))ᵀ :=
    matrixLieDifferential_normalized_root_pair θ hs hi R hR hRθ (φ i.1)
      (hφ i.1).2.2.2.2.2
  have hroot (i : Φ) (X : a) : ⁅(X : L), E i⁆ = α i X • E i :=
    (mem_weightSpace (M := L) _ _).mp (hφ i.1).2.2.2.1 X
  have hreflection (i : Φ) (X : a) :
      LieGroups.lieAdjoint (I := I) (r i : G) (X : L) =
        (X : L) - α i X • (Hα i : L) :=
    normalizedQuarterRotation_lieAdjoint_cartan_of_faithful R hR hRi ha
      (hφ i.1) (hrot i.1) (f i.1) (hf i.1) (hdf i.1) X
  obtain ⟨uN, huN⟩ := exists_compactNormalizer_positive_translate_of_trace_root_data
    C a hab hAd D hD α E F Hα hE hEF htranspose hroot r hreflection
      H₀ (fun i ↦ hpositive i.1 i.2) H hH
  obtain ⟨u, hu, hueq⟩ := uN.property.1
  have huval : (u : G) = (uN : G) := hueq
  have hmap : a.map (LieGroups.lieAdjointEquiv (I := I) (u : G)).toLieHom = a := by
    rw [huval]
    exact uN.property.2
  refine ⟨u, hu, hmap, ?_⟩
  intro i hi
  have hp := huN ⟨i, hi⟩
  simp only [α, ← huval] at hp
  change 0 < i.1
    (((LieGroups.lieAdjointEquiv (I := I) (u : G)).ofSubalgebras a a hmap) H) at hp
  exact hp

end Langlands.RealCoveringGroups
