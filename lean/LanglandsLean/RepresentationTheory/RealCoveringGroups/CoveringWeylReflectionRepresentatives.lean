import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanRootComparison
import LieGroups.HomomorphismLieAlgebra

/-! # Compact reflection representatives on the pullback Cartan -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E F Ghat G K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace E Ghat] [LieGroup 𝓘(ℝ, E) ∞ Ghat]
  [Group G] [TopologicalSpace G] [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
  [Group K]

local notation "Lhat" => GroupLieAlgebra 𝓘(ℝ, E) Ghat
local notation "L" => GroupLieAlgebra 𝓘(ℝ, F) G

local instance coveringWeylReflectionRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance coveringWeylReflectionTangentFinite : FiniteDimensional ℝ Lhat :=
  inferInstanceAs (FiniteDimensional ℝ E)

local instance baseWeylReflectionTangentFinite : FiniteDimensional ℝ L :=
  inferInstanceAs (FiniteDimensional ℝ F)

set_option backward.isDefEq.respectTransparency false in
/-- The action of a compact root reflection on the base Cartan lifts
to the coroot reflection on the inverse-image Cartan.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem exists_covering_reflection_representatives_of_projected
    [IsKilling ℝ L] (q : Ghat →* G) (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ q)
    (r : Lhat ≃ₗ⁅ℝ⁆ L)
    (hr : ∀ X : Lhat, r X = LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) q X)
    (i : K →* Ghat) (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L]
    (hR : ∀ α : a.root, ∃ k : K, ∀ X : a,
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (q (i k)) (X : L) =
        (X : L) - α.1 X • (IsKilling.coroot α.1 : L)) :
    let b := a.comap r.toLieHom
    let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv r a
    let : IsKilling ℝ Lhat := r.symm.isKilling
    ∀ β : b.root, ∃ k : K, ∀ X : b,
      LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (i k) (X : Lhat) =
        (X : Lhat) - β.1 X • (IsKilling.coroot β.1 : Lhat) := by
  intro b hCartan hKilling β
  obtain ⟨e, hval, _⟩ := exists_rootEquiv_comap_lieEquiv r a
  obtain ⟨α, rfl⟩ := e.surjective β
  obtain ⟨k, hk⟩ := hR α
  refine ⟨k, fun X ↦ r.injective ?_⟩
  have hAd : r (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (i k) (X : Lhat)) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (q (i k)) (r (X : Lhat)) := by
    rw [hr, hr]
    exact LieGroups.homLieDifferential_adjoint q hq (i k) X
  let Y : a := ⟨r (X : Lhat), X.property⟩
  have hc := coroot_comap_lieEquiv_of_root_values r a α (e α) (hval α)
  change r (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (i k) (X : Lhat)) =
    r ((X : Lhat) - (e α).1 X • (IsKilling.coroot (e α).1 : Lhat))
  rw [hAd, hk Y, map_sub, map_smul, hc, hval α X]

end Langlands.RealCoveringGroups
