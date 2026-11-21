import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LieGroups.HomomorphismLieAlgebra

/-!
# The actual adjoint comparison and original Lie normalizers

The original differential relation determines the actual adjoint
intertwining identity at every element of the original common group.
The resulting Lie normalizer comparison applies to original subgroups
when their Lie-normalizer characterizations have been proved.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalAdjointNormalizerRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section LieAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- An original Lie equivalence intertwining two original automorphisms
identifies their original subalgebra-normalizer conditions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem lieSubalgebra_normalized_iff_of_intertwining
    {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    (e : L ≃ₗ⁅ℝ⁆ M) (A : L ≃ₗ⁅ℝ⁆ L) (C : M ≃ₗ⁅ℝ⁆ M)
    (S : LieSubalgebra ℝ L) (T : LieSubalgebra ℝ M)
    (hST : S.map e.toLieHom = T) (he : ∀ X, e (A X) = C (e X)) :
    S.map A.toLieHom = S ↔ T.map C.toLieHom = T := by
  have hback (U : LieSubalgebra ℝ L) :
      (U.map e.toLieHom).map e.symm.toLieHom = U := by
    ext X
    constructor
    · rintro ⟨Y, ⟨Z, hZ, rfl⟩, rfl⟩
      simpa only [e.symm_apply_apply] using hZ
    · intro hX
      exact ⟨e X, ⟨X, hX, rfl⟩, e.symm_apply_apply X⟩
  have hcomm : (S.map A.toLieHom).map e.toLieHom = T.map C.toLieHom := by
    ext X
    constructor
    · rintro ⟨Y, ⟨Z, hZ, rfl⟩, rfl⟩
      exact ⟨e Z, hST ▸ (show e Z ∈ S.map e.toLieHom from ⟨Z, hZ, rfl⟩),
        (he Z).symm⟩
    · rintro ⟨Y, hY, rfl⟩
      obtain ⟨Z, hZ, hZY⟩ : Y ∈ S.map e.toLieHom := hST.symm ▸ hY
      exact ⟨A Z, ⟨Z, hZ, rfl⟩, (he Z).trans (congrArg C hZY)⟩
  constructor
  · intro hA
    rw [hA, hST] at hcomm
    exact hcomm.symm
  · intro hC
    have hh : (S.map A.toLieHom).map e.toLieHom = S.map e.toLieHom :=
      hcomm.trans (hC.trans hST.symm)
    have hh' := congrArg (fun U : LieSubalgebra ℝ M ↦ U.map e.symm.toLieHom) hh
    simpa only [hback] using hh'

end LieAlgebra

section Groups

variable {EE EG₁ EG₂ E G₁ G₂ : Type*}
  [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁]
  [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂]
  [Group E] [TopologicalSpace E] [ChartedSpace EE E] [LieGroup 𝓘(ℝ, EE) ∞ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace EG₁ G₁] [LieGroup 𝓘(ℝ, EG₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace EG₂ G₂] [LieGroup 𝓘(ℝ, EG₂) ∞ G₂]

set_option backward.isDefEq.respectTransparency false in
/-- The actual original homomorphism differentials determine the full
actual original adjoint intertwining identity.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem lieAdjoint_intertwining_of_differential_relation
    (p₁ : E →* G₁) (p₂ : E →* G₂)
    (hp₁ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ p₁)
    (hp₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ p₂)
    (e : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)
    (hsurj : Function.Surjective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁))
    (hrel : ∀ X, LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ X =
      e (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ X)) :
    ∀ x Y, e (LieGroups.lieAdjoint (I := 𝓘(ℝ, EG₁)) (p₁ x) Y) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, EG₂)) (p₂ x) (e Y) := by
  intro x Y
  obtain ⟨X, rfl⟩ := hsurj Y
  calc
    e (LieGroups.lieAdjoint (I := 𝓘(ℝ, EG₁)) (p₁ x)
        (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ X)) =
        e (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁
          (LieGroups.lieAdjoint (I := 𝓘(ℝ, EE)) x X)) := by
      rw [LieGroups.homLieDifferential_adjoint p₁ hp₁]
    _ = LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂
        (LieGroups.lieAdjoint (I := 𝓘(ℝ, EE)) x X) := (hrel _).symm
    _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, EG₂)) (p₂ x)
        (e (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ X)) := by
      rw [LieGroups.homLieDifferential_adjoint p₂ hp₂, hrel X]

set_option backward.isDefEq.respectTransparency false in
/-- The actual original adjoint comparison identifies inverse images of
original subgroups characterized as normalizers of their original Lie
subalgebras. Such characterizations remain explicit here and must be
derived for each original geometric Borel in its application.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem subgroupPreimages_eq_of_lieNormalizer_characterization
    (p₁ : E →* G₁) (p₂ : E →* G₂)
    (hp₁ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₁) ∞ p₁)
    (hp₂ : ContMDiff 𝓘(ℝ, EE) 𝓘(ℝ, EG₂) ∞ p₂)
    (e : GroupLieAlgebra 𝓘(ℝ, EG₁) G₁ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG₂) G₂)
    (hsurj : Function.Surjective (LieGroups.homLieDifferential
      (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁))
    (hrel : ∀ X, LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₂)) p₂ X =
      e (LieGroups.homLieDifferential (I := 𝓘(ℝ, EE)) (J := 𝓘(ℝ, EG₁)) p₁ X))
    (B₁ : Subgroup G₁) (B₂ : Subgroup G₂)
    (b₁ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₁) G₁))
    (b₂ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG₂) G₂))
    (hB₁ : ∀ g, g ∈ B₁ ↔
      b₁.map (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG₁)) g).toLieHom = b₁)
    (hB₂ : ∀ g, g ∈ B₂ ↔
      b₂.map (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG₂)) g).toLieHom = b₂)
    (hmap : b₁.map e.toLieHom = b₂) : B₁.comap p₁ = B₂.comap p₂ := by
  have hintertwine := lieAdjoint_intertwining_of_differential_relation
    p₁ p₂ hp₁ hp₂ e hsurj hrel
  ext x
  change p₁ x ∈ B₁ ↔ p₂ x ∈ B₂
  rw [hB₁, hB₂]
  exact lieSubalgebra_normalized_iff_of_intertwining e
    (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG₁)) (p₁ x))
    (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, EG₂)) (p₂ x))
    b₁ b₂ hmap (hintertwine x)

end Groups

end Langlands.RealCoveringGroups
