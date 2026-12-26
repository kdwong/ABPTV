import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizedPositiveChamber
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootSigns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleSplitCartan

/-!
# A regular original direction in the prescribed original chamber

The original faithful Cartan realization gives the central radical.
The exact original Cartan centralizer identity survives the actual
compact normalizer correction giving the prescribed original signs.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] finiteDimensionalGroupLieAlgebra

/-!
## Matching every root sign for the original normalized root family

The original compact translate is positive on every original root
positive at the prescribed original regular direction. The actual
Cartan involution supplies opposite roots, hence all remaining signs.
-/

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

set_option backward.isDefEq.respectTransparency false in
/-- The original Lie equivalence transports the exact original Cartan
centralizer identity without a rank or regularity assumption.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem centralizer_identity_transport_of_cartan_map
    {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    (e : L ≃ₗ⁅ℝ⁆ M) (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ M)
    (hmap : a.map e.toLieHom = b) (H : a)
    (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a) :
    ∀ X : M, ⁅e (H : L), X⁆ = 0 ↔ X ∈ b := by
  intro X
  constructor
  · intro hX
    have hpre : e.symm X ∈ a := (hH _).mp (by
      apply e.injective
      change e ⁅(H : L), e.symm X⁆ = e 0
      rw [e.map_lie, e.apply_symm_apply, map_zero]
      exact hX)
    rw [← hmap]
    exact ⟨e.symm X, hpre, e.apply_symm_apply X⟩
  · intro hX
    obtain ⟨Y, hY, rfl⟩ : X ∈ a.map e.toLieHom := hmap.symm ▸ hX
    change ⁅e (H : L), e Y⁆ = 0
    rw [← e.map_lie, (hH Y).mpr hY, map_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The prescribed original regular chamber contains an original
Cartan vector with exactly the original Cartan as its full centralizer.
All reductivity and compact positive-system conclusions are derived
from the original faithful Cartan and normalized root hypotheses.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_positive_regular_direction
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
    (H₀ : a) (hreg₀ : ∀ i : a.root, i.1 H₀ ≠ 0) :
    ∃ H : a,
      (∀ X : GroupLieAlgebra 𝓘(ℝ, EG) G,
        ⁅(H : GroupLieAlgebra 𝓘(ℝ, EG) G), X⁆ = 0 ↔ X ∈ a) ∧
      (∀ i : a.root, i.1 H ≠ 0) ∧
      ∀ i : a.root, 0 < i.1 H ↔ 0 < i.1 H₀ := by
  let I := 𝓘(ℝ, EG)
  let L := GroupLieAlgebra I G
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ EG)
  have hpos : (cartanForm (derivedLieEquiv (mulAutDifferential θ hs hi))).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_group θ hs hi R hRi hR.continuous hRθ
  let : HasCentralRadical ℝ L :=
    hasCentralRadical_of_posDef_derived_cartanForm (mulAutDifferential θ hs hi) hpos
  obtain ⟨J, hJ⟩ := exists_element_centralizer_eq_of_splitCartan a hab
  obtain ⟨u, hu, hmap, hsign, hreg⟩ :=
    exists_original_compactIdentity_normalizer_matching_positive_system θ hs hi
      R hR hRi hRθ a ha hab φ rot hφ hrot f hf hdf H₀ hreg₀ J hJ
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  let H := (A.ofSubalgebras a a hmap) J
  refine ⟨H, ?_, hreg, hsign⟩
  exact centralizer_identity_transport_of_cartan_map A a a hmap J hJ

end Langlands.RealCoveringGroups
