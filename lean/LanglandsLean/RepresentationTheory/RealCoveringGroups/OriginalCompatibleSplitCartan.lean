import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompatibleCartanLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanCompactConjugacy

/-!
# Matching the original Cartan involution and original split Cartan

The original local Lie equivalence receives two actual inner corrections
in the original target group. The first corrects the full involution;
the second, in the original compact identity component, matches the
original split Cartans and preserves the involution identity.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open Topology LieAlgebra LieModule
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local instance originalCompatibleSplitRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- The original local Lie equivalence can be corrected by actual target
inner conjugations so that it simultaneously intertwines the original
full involutions and maps the original source split Cartan onto the
original target split Cartan.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_localLieEquiv_matching_cartan
    {L E G : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    (hθinv : Function.Involutive θ)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (R : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R)
    (hRi : Function.Injective R)
    (hRθ : ∀ g, (R (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((R g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (θ₁ : L ≃ₗ⁅ℝ⁆ L) (hinv₁ : Function.Involutive θ₁)
    (hpos₁ : (cartanForm (derivedLieEquiv θ₁)).toQuadraticMap.PosDef)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [b.IsCartanSubalgebra] [IsTriangularizable ℝ b (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (ha : ∀ X : a, θ₁ (X : L) = -(X : L))
    (hb : ∀ X : b, mulAutDifferential θ hs hi
      (X : GroupLieAlgebra 𝓘(ℝ, E) G) = -(X : GroupLieAlgebra 𝓘(ℝ, E) G))
    (hab : ∀ X Y : a, ⁅(X : L), (Y : L)⁆ = 0)
    (hbb : ∀ X Y : b,
      ⁅(X : GroupLieAlgebra 𝓘(ℝ, E) G), (Y : GroupLieAlgebra 𝓘(ℝ, E) G)⁆ = 0)
    (e₀ : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G) :
    let I := 𝓘(ℝ, E)
    ∃ (Y : derivedSeries ℝ (GroupLieAlgebra I G) 1)
      (u : cartanFixedSubgroup θ) (e : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G),
      lieGroupExp (I := I) (Y : GroupLieAlgebra I G) ∈
        Subgroup.connectedComponentOfOne G ∧
      u ∈ connectedComponent (1 : cartanFixedSubgroup θ) ∧
      (∀ X : L, e X = LieGroups.lieAdjoint (I := I) (u : G)
        ((LieGroups.lieAdjointEquiv (I := I)
          (lieGroupExp (I := I) (Y : GroupLieAlgebra I G))).symm (e₀ X))) ∧
      (∀ X : L, e (θ₁ X) = mulAutDifferential θ hs hi (e X)) ∧
      a.map e.toLieHom = b := by
  dsimp only
  let I := 𝓘(ℝ, E)
  let M := GroupLieAlgebra I G
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : FiniteDimensional ℝ M := inferInstanceAs (FiniteDimensional ℝ E)
  let : HasCentralRadical ℝ L :=
    hasCentralRadical_of_posDef_derived_cartanForm θ₁ hpos₁
  let θ₂ := mulAutDifferential θ hs hi
  have hinv₂ : Function.Involutive θ₂ := mfderiv_one_involutive θ hs hθinv
  have hpos₂ : (cartanForm (derivedLieEquiv θ₂)).toQuadraticMap.PosDef :=
    posDef_derived_cartanForm_of_faithful_group θ hs hi R hRi hR.continuous hRθ
  have hZ₁ (Z : L) (hZ : Z ∈ center ℝ L) : θ₁ Z = -Z :=
    ha ⟨Z, Langlands.RootData.center_le_of_isCartanSubalgebra a hZ⟩
  have hZ₂ (Z : M) (hZ : Z ∈ center ℝ M) : θ₂ Z = -Z :=
    hb ⟨Z, Langlands.RootData.center_le_of_isCartanSubalgebra b hZ⟩
  let : HasCentralRadical ℝ M :=
    hasCentralRadical_of_posDef_derived_cartanForm θ₂ hpos₂
  let : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRi]; infer_instance
  have hRd : Function.Injective (LieGroups.homLieDifferential
      (I := I) (J := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) R) :=
    injective_mfderiv_of_finite_ker R hR
  obtain ⟨Y, f, hg, hf, hθf⟩ :=
    exists_original_localLieEquiv_intertwining_cartanInvolutions I R hR hRd
      e₀ θ₁ θ₂ hinv₁ hinv₂ hpos₁ hpos₂ hZ₁ hZ₂
  obtain ⟨H, hH⟩ := exists_element_centralizer_eq_of_splitCartan a hab
  obtain ⟨J, hJ⟩ := exists_element_centralizer_eq_of_splitCartan b hbb
  let c := a.map f.toLieHom
  let Hc : c := ⟨f (H : L), ⟨(H : L), H.property, rfl⟩⟩
  have hc (X : c) : θ₂ (X : M) = -(X : M) := by
    obtain ⟨Z, hZ, hZX⟩ := X.property
    change θ₂ (X : M) = -(X : M)
    rw [← hZX]
    change θ₂ (f Z) = -(f Z)
    rw [← hθf, ha ⟨Z, hZ⟩, map_neg]
  have hcc (X Z : c) : ⁅(X : M), (Z : M)⁆ = 0 := by
    obtain ⟨X₀, hX₀, hX⟩ := X.property
    obtain ⟨Z₀, hZ₀, hZ⟩ := Z.property
    rw [← hX, ← hZ]
    change ⁅f X₀, f Z₀⁆ = 0
    rw [← f.map_lie, hab ⟨X₀, hX₀⟩ ⟨Z₀, hZ₀⟩, map_zero]
  have hHc (X : M) : ⁅(Hc : M), X⁆ = 0 ↔ X ∈ c := by
    constructor
    · intro hX
      have hpre : f.symm X ∈ a := (hH _).mp (by
        apply f.injective
        change f ⁅(H : L), f.symm X⁆ = f 0
        rw [f.map_lie, f.apply_symm_apply, map_zero]
        exact hX)
      exact ⟨f.symm X, hpre, f.apply_symm_apply X⟩
    · rintro ⟨Z, hZ, rfl⟩
      change ⁅f (H : L), f Z⁆ = 0
      rw [← f.map_lie, (hH Z).mpr hZ, map_zero]
  obtain ⟨u, hu, hmap⟩ := exists_compactIdentity_lieAdjoint_maps_splitCartan_of_regular
    θ hs hi R hR hRi hRθ c b hc hb hcc hbb Hc J hHc hJ
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  let e := f.trans A
  have hcomm (X : M) : θ₂ (A X) = A (θ₂ X) := by
    change LieGroups.homLieDifferential (I := I) (J := I) θ.toMonoidHom
      (LieGroups.lieAdjoint (I := I) (u : G) X) = _
    rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (u : G) X]
    change LieGroups.lieAdjoint (I := I) (θ u) (θ₂ X) = _
    rw [(mem_cartanFixedSubgroup θ (u : G)).mp u.property]
    rfl
  refine ⟨Y, u, e, hg, hu, ?_, ?_, ?_⟩
  · intro X
    change A (f X) = _
    rw [hf X]
    rfl
  · intro X
    change A (f (θ₁ X)) = θ₂ (A (f X))
    rw [hθf, hcomm]
  · ext Z
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact hmap ▸ (show A (f X) ∈ c.map A.toLieHom from
        ⟨f X, ⟨X, hX, rfl⟩, rfl⟩)
    · intro hZ
      obtain ⟨W, ⟨X, hX, hXW⟩, hWZ⟩ : Z ∈ c.map A.toLieHom := hmap.symm ▸ hZ
      refine ⟨X, hX, ?_⟩
      change A (f X) = Z
      change f X = W at hXW
      rw [hXW]
      change A W = Z at hWZ
      exact hWZ

end Langlands.RealCoveringGroups
