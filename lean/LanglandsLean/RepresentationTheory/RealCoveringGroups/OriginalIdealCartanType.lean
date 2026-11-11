import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealLongCorootComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitComplexCartanType

/-!
# Type and lengths at the prescribed original ideal Cartan

Home node: unitary_shimura.original_ideal_cartan_type.
The prescribed fundamental Cartan is reached by actual original compact
conjugacy. Its type and length comparisons are conclusions.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalIdealCartanTypeRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalIdealCartanTypeTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

set_option maxHeartbeats 800000 in
/-- The original splitting Cartan and prescribed fundamental Cartan of
an original ideal have the same type and canonically matched root lengths.

Blueprint: unitary_shimura.original_ideal_cartan_type
-/
theorem exists_rootEquiv_prescribed_ideal_fundamentalCartan
    (p : K →* G) (hp : ContMDiff IK IG ∞ p)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (hpf : ∀ k, θ (p k) = p k)
    (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
    (Q : LieIdeal ℝ L) [IsKilling ℝ Q] [LieAlgebra.IsSemisimple ℝ Q]
    (θQ : Q ≃ₗ⁅ℝ⁆ Q) (hCartan : IsCartanInvolution θQ)
    (hθincl : ∀ X : Q, (θQ X : L) = mulAutDifferential θ hs hi (X : L))
    (a : LieSubalgebra ℝ Q) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Q]
    [Nonempty a.root]
    (ha : ∀ H : a, θQ (H : Q) = -(H : Q))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Q)
    (hφ : ∀ α, φ α ≠ 0)
    (he : ∀ α, φ α sl2E ∈ weightSpace Q (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θQ (φ α X))
    (b : LieSubalgebra ℝ Q) [b.IsCartanSubalgebra]
    (hcent : ∀ X : fixedLieSubalgebra θQ,
      (∀ Y ∈ b ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∃ F : a.root ≃ bC.root,
      (∀ α, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α =
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength (F α)) ∧
      ∀ (Δ : (IsKilling.rootSystem a).Base) (Δ' : (IsKilling.rootSystem bC).Base)
        (t : TauCeti.DynkinType),
        TauCeti.HasCartanType (IsKilling.rootSystem a) Δ t ↔
          TauCeti.HasCartanType (IsKilling.rootSystem bC) Δ' t := by
  classical
  intro bC _ _
  let P := IsKilling.rootSystem a
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ
    ((P.posRootForm ℤ).rootLength) Finset.univ_nonempty
  have hmax (j : a.root) : (P.posRootForm ℤ).rootLength j ≤
      (P.posRootForm ℤ).rootLength i := himax j (Finset.mem_univ j)
  obtain ⟨c, b₁, hb₁, _, hb₁C, hc₁, _⟩ :=
    exists_fundamentalCartan_with_prescribed_maximal_root a θQ ha φ hφ he hτ i hmax
  let : b₁.IsCartanSubalgebra := hb₁
  obtain ⟨k, d, _, hdb⟩ := exists_compact_maps_ideal_fundamentalCartan
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl b₁ b hc₁ hcent
  let C := c.trans (complexificationLieEquiv d)
  have hmap : (complexifiedLieSubalgebra a).map C.toLieHom = bC := by
    have hcomp : (complexifiedLieSubalgebra a).map C.toLieHom =
        ((complexifiedLieSubalgebra a).map c.toLieHom).map
          (complexificationLieEquiv d).toLieHom := by
      ext X
      constructor
      · rintro ⟨Y, hY, rfl⟩
        exact ⟨c Y, ⟨Y, hY, rfl⟩, rfl⟩
      · rintro ⟨Y, ⟨Z, hZ, rfl⟩, rfl⟩
        exact ⟨Z, hZ, rfl⟩
    rw [hcomp, ← hb₁C, ← complexifiedLieSubalgebra_map_lieEquiv b₁ d, hdb]
  have hresult (t : LieSubalgebra ℂ (ℂ ⊗[ℝ] Q)) [t.IsCartanSubalgebra]
      (ht : (complexifiedLieSubalgebra a).map C.toLieHom = t) :
      ∃ F : a.root ≃ t.root,
        (∀ α, (P.posRootForm ℤ).rootLength α =
          ((IsKilling.rootSystem t).posRootForm ℤ).rootLength (F α)) ∧
        ∀ (Δ : P.Base) (Δ' : (IsKilling.rootSystem t).Base) (u : TauCeti.DynkinType),
          TauCeti.HasCartanType P Δ u ↔ TauCeti.HasCartanType (IsKilling.rootSystem t) Δ' u := by
    subst t
    obtain ⟨F, _, _, _, hlength⟩ := exists_cayleyCartan_rootEquiv_preserves_length a C
    exact ⟨F, hlength, hasCartanType_cayleyCartan_iff a C⟩
  exact hresult bC hmap

end Langlands.RealCoveringGroups
