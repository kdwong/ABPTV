import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPositiveRegularDirection

/-!
# Compatible original involutions, Cartans and positive systems

The original Cartan-matching equivalence transports the original exact
centralizer identity. The actual original compact normalizer correction
then gives the prescribed target signs while retaining full involution
intertwining and its explicit original adjoint formula.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalNormalizedPositiveFiniteDimension

local instance originalCompatiblePositiveCartanRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- An actual original compact adjoint correction matches the target
positive system and retains both original full involutions and Cartans.
The actual correction formula is kept for the final Cartan-dual map.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_compact_corrected_positive_cartan_equivalence
    {L EG EK G : Type*}
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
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
    (θ₁ : L ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (hb : ∀ X : b, mulAutDifferential θ hs hi
      (X : GroupLieAlgebra 𝓘(ℝ, EG) G) = -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (hbb : ∀ X Y : b,
      ⁅(X : GroupLieAlgebra 𝓘(ℝ, EG) G), (Y : GroupLieAlgebra 𝓘(ℝ, EG) G)⁆ = 0)
    (φ : b.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : b.root → ℝ → cartanFixedSubgroup θ)
    (hφ : ∀ i : b.root, IsNormalizedRootHom
      (IG := 𝓘(ℝ, EG)) (IC := 𝓘(ℝ, EK)) b (cartanFixedSubgroup θ).subtype
        θ hs hi i (φ i))
    (hrot : ∀ i, IsNormalizedRootRotation
      (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
        (cartanFixedSubgroup θ).subtype (φ i) (rot i))
    (f : b.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (f i))
    (hdf : ∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (f i) 1 X = φ i (sl2TangentLieEquiv X))
    (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hmap : a.map e.toLieHom = b)
    (hθe : ∀ X : L, e (θ₁ X) = mulAutDifferential θ hs hi (e X))
    (H : a) (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a)
    (H₀ : b) (hreg₀ : ∀ i : b.root, i.1 H₀ ≠ 0) :
    ∃ (u : cartanFixedSubgroup θ)
      (e' : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G),
      u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      (∀ X : L, e' X = LieGroups.lieAdjoint (I := 𝓘(ℝ, EG)) (u : G) (e X)) ∧
      (∀ X : L, e' (θ₁ X) = mulAutDifferential θ hs hi (e' X)) ∧
      ∃ hmap' : a.map e'.toLieHom = b,
        (∀ i : b.root, 0 < i.1 ((e'.ofSubalgebras a b hmap') H) ↔ 0 < i.1 H₀) ∧
        ∀ i : b.root, i.1 ((e'.ofSubalgebras a b hmap') H) ≠ 0 := by
  let I := 𝓘(ℝ, EG)
  let M := GroupLieAlgebra I G
  let : CompleteSpace EG := FiniteDimensional.complete ℝ EG
  let : FiniteDimensional ℝ M := inferInstanceAs (FiniteDimensional ℝ EG)
  let J := (e.ofSubalgebras a b hmap) H
  have hJ : ∀ X : M, ⁅(J : M), X⁆ = 0 ↔ X ∈ b :=
    centralizer_identity_transport_of_cartan_map e a b hmap H hH
  obtain ⟨u, hu, huMap, hsign, hreg⟩ :=
    exists_original_compactIdentity_normalizer_matching_positive_system θ hs hi
      R hR hRi hRθ b hb hbb φ rot hφ hrot f hf hdf H₀ hreg₀ J hJ
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  let e' := e.trans A
  have hmap' : a.map e'.toLieHom = b := by
    calc
      a.map e'.toLieHom = (a.map e.toLieHom).map A.toLieHom := by
        ext X
        simp only [LieSubalgebra.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨x, hx, rfl⟩, h⟩
          exact ⟨x, hx, h⟩
      _ = b := by rw [hmap, huMap]
  have hcomm (X : M) : mulAutDifferential θ hs hi (A X) =
      A (mulAutDifferential θ hs hi X) := by
    change LieGroups.homLieDifferential (I := I) (J := I) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := I) (u : G) X) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (u : G) X]
    change LieGroups.lieAdjoint (I := I) (θ u) (mulAutDifferential θ hs hi X) = _
    rw [(mem_cartanFixedSubgroup θ (u : G)).mp u.property]
    rfl
  have hJ' : (e'.ofSubalgebras a b hmap') H =
      (A.ofSubalgebras b b huMap) J := Subtype.ext rfl
  refine ⟨u, e', hu, (fun X ↦ rfl), ?_, hmap', ?_, ?_⟩
  · intro X
    change A (e (θ₁ X)) = mulAutDifferential θ hs hi (A (e X))
    rw [hθe, hcomm]
  · intro i
    rw [hJ']
    exact hsign i
  · intro i
    rw [hJ']
    exact hreg i

end Langlands.RealCoveringGroups
