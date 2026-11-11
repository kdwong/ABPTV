import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedPositiveChamber
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSigns

/-!
# Matching every root sign for the original normalized root family

The original compact translate is positive on every original root
positive at the prescribed original regular direction. The actual
Cartan involution supplies opposite roots, hence all remaining signs.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalNormalizedPositiveFiniteDimension

local instance originalNormalizedPositiveSystemsRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original normalized roots and rotations give an original
compact identity-component normalizer element matching all signs of
the prescribed original regular Cartan direction.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_compactIdentity_normalizer_matching_positive_system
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
    (H₀ : a) (hreg₀ : ∀ i : a.root, i.1 H₀ ≠ 0)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
      ⁅(H : GroupLieAlgebra 𝓘(ℝ, EG) G), X⁆ = 0 ↔ X ∈ a) :
    ∃ u : cartanFixedSubgroup θ,
      u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      ∃ hmap : a.map (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).toLieHom = a,
        (∀ i : a.root, 0 < i.1
          (((LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).ofSubalgebras a a hmap) H) ↔ 0 < i.1 H₀) ∧
        ∀ i : a.root, i.1
          (((LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG)) (u : G)).ofSubalgebras a a hmap) H) ≠ 0 := by
  classical
  let : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G) :=
    inferInstanceAs (FiniteDimensional ℝ EG)
  let positive : Finset a.root := Finset.univ.filter (fun i ↦ 0 < i.1 H₀)
  have hpositive (i : a.root) (hi : i ∈ positive) : 0 < i.1 H₀ :=
    (Finset.mem_filter.mp hi).2
  obtain ⟨u, hu, hmap, hp⟩ :=
    exists_original_compactIdentity_normalizer_positive_translate θ hs hi R hR hRi hRθ
      a ha hab φ rot hφ hrot f hf hdf positive H₀ hpositive H hH
  refine ⟨u, hu, hmap, ?_⟩
  apply root_signs_eq_of_positive_imp_of_cartan_negation a
    (mulAutDifferential θ hs hi) ha H₀ _ hreg₀
  intro i hi
  exact hp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

end Langlands.RealCoveringGroups
