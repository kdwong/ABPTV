import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverFactorization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteComponentVectorCharacters
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # Descent of the specified Borel logarithm -/

noncomputable section

open LieAlgebra LieGroups RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

/-- The specified Borel logarithm is smooth and has the prescribed
Cartan differential in the compatible charts of the original Borel.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def OriginalBorelLogarithmInCompatibleCharts
    {EG V G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (B : Subgroup G) (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    (c : a ≃ₗ[ℝ] V) (ℓ : B →* Multiplicative V) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E B] [LieGroup 𝓘(ℝ, E) ∞ B]
    (hB : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EG) ∞ B.subtype),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun x : B ↦ (ℓ x).toAdd) ∧
      ∀ (X : GroupLieAlgebra 𝓘(ℝ, E) B) (hX : homLieHom B.subtype hB X ∈ a),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun x : B ↦ (ℓ x).toAdd) 1 X =
          c ⟨homLieHom B.subtype hB X, hX⟩

set_option backward.isDefEq.respectTransparency false in
/-- The specified Borel logarithm and its full Cartan differential
descend along a surjective local diffeomorphism. The coordinates
on the Cartan are unchanged by this descent.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalBorel_logarithm_of_localDiffeomorph
    {E₀ E₁ EG V B₀ B₁ G : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group B₀] [TopologicalSpace B₀] [ChartedSpace E₀ B₀] [LieGroup 𝓘(ℝ, E₀) ∞ B₀]
    [Group B₁] [TopologicalSpace B₁] [ChartedSpace E₁ B₁] [LieGroup 𝓘(ℝ, E₁) ∞ B₁]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (q : B₀ →* B₁) (hs : Function.Surjective q) (hq : IsLocalDiffeomorph 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) ∞ q)
    (j : B₁ →* G) (hj : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, EG) ∞ j)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) (c : a ≃ₗ[ℝ] V)
    (ℓ : B₁ →* Multiplicative V)
    (hℓ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, V) ∞ (fun x : B₀ ↦ (ℓ (q x)).toAdd))
    (hcartan : ∀ (Z : GroupLieAlgebra 𝓘(ℝ, E₀) B₀)
      (hZ : homLieHom (j.comp q) (hj.comp hq.contMDiff) Z ∈ a),
      mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, V) (fun x : B₀ ↦ (ℓ (q x)).toAdd) 1 Z =
        c ⟨homLieHom (j.comp q) (hj.comp hq.contMDiff) Z, hZ⟩) :
    ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, V) ∞ (fun x : B₁ ↦ (ℓ x).toAdd) ∧
      ∀ (X : GroupLieAlgebra 𝓘(ℝ, E₁) B₁) (hX : homLieHom j hj X ∈ a),
        mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, V) (fun x : B₁ ↦ (ℓ x).toAdd) 1 X =
          c ⟨homLieHom j hj X, hX⟩ := by
  let f := fun x : B₁ ↦ (ℓ x).toAdd
  have hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, V) ∞ f :=
    (contMDiff_iff_comp_of_surjective_isLocalDiffeomorph q hs hq f).mpr hℓ
  refine ⟨hf, fun X hX ↦ ?_⟩
  have hdq : Function.Surjective (homLieDifferential (I := 𝓘(ℝ, E₀)) (J := 𝓘(ℝ, E₁)) q) :=
    ((hq (1 : B₀)).mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨Z, hqZ⟩ := hdq X
  have hjq : homLieHom (j.comp q) (hj.comp hq.contMDiff) Z = homLieHom j hj X := by
    have hd := DFunLike.congr_fun (homLieDifferential_comp q j hq.contMDiff hj) Z
    exact hd.trans (congrArg (homLieHom j hj) hqZ)
  have hZ : homLieHom (j.comp q) (hj.comp hq.contMDiff) Z ∈ a := hjq.symm ▸ hX
  have hd := mfderiv_comp_apply_of_eq (x := (1 : B₀)) (hf.mdifferentiableAt (by simp))
    (hq.contMDiff.mdifferentiableAt (by simp)) q.map_one Z
  change mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, V) (fun x : B₀ ↦ (ℓ (q x)).toAdd) 1 Z =
    mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, V) f 1
      (homLieDifferential (I := 𝓘(ℝ, E₀)) (J := 𝓘(ℝ, E₁)) q Z) at hd
  rw [hqZ] at hd
  exact hd.symm.trans ((hcartan Z hZ).trans (congrArg c (Subtype.ext hjq)))

set_option backward.isDefEq.respectTransparency false in
/-- For the inverse image of an actual Borel under a double cover,
the two logarithm assertions descend in the given compatible Lie
group charts.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalBorel_logarithm_of_covering
    {E₀ E₁ EG V X G : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (C : AlgebraicDoubleCover G X) (hC : IsTopologicalDoubleCover C) (B : Subgroup G)
    [ChartedSpace E₀ (C.preimage B)] [LieGroup 𝓘(ℝ, E₀) ∞ (C.preimage B)]
    [ChartedSpace E₁ B] [LieGroup 𝓘(ℝ, E₁) ∞ B]
    (hB : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, EG) ∞ B.subtype)
    (hB₀ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, EG) ∞ (C.proj.comp (C.preimage B).subtype))
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) (c : a ≃ₗ[ℝ] V)
    (ℓ : B →* Multiplicative V)
    (hℓ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, V) ∞
      (fun x : C.preimage B ↦ (ℓ (C.proj.subgroupComap B x)).toAdd))
    (hcartan : ∀ (Z : GroupLieAlgebra 𝓘(ℝ, E₀) (C.preimage B))
      (hZ : homLieHom (C.proj.comp (C.preimage B).subtype) hB₀ Z ∈ a),
      mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, V) (fun x : C.preimage B ↦ (ℓ (C.proj.subgroupComap B x)).toAdd) 1 Z =
        c ⟨homLieHom (C.proj.comp (C.preimage B).subtype) hB₀ Z, hZ⟩) :
    ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, V) ∞ (fun x : B ↦ (ℓ x).toAdd) ∧
      ∀ (X : GroupLieAlgebra 𝓘(ℝ, E₁) B) (hX : homLieHom B.subtype hB X ∈ a),
        mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, V) (fun x : B ↦ (ℓ x).toAdd) 1 X =
          c ⟨homLieHom B.subtype hB X, hX⟩ := by
  let q : C.preimage B →* B := C.proj.subgroupComap B
  have hqcov := preimage_proj_isCoveringMap C B hC
  have hqs : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) ∞ q :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom q hqcov.continuous
  let : Finite (C.proj.comp (C.preimage B).subtype).ker := preimage_proj_comp_ker_finite C B
  have hker : q.ker = (C.proj.comp (C.preimage B).subtype).ker := by
    ext x
    exact ⟨fun hx ↦ congrArg Subtype.val hx, fun hx ↦ Subtype.ext hx⟩
  let : Finite q.ker := hker.symm ▸ inferInstanceAs (Finite (C.proj.comp (C.preimage B).subtype).ker)
  have hqd := isLocalDiffeomorph_of_finite_ker q hqs hqcov
  exact originalBorel_logarithm_of_localDiffeomorph q (preimage_proj_surjective C B) hqd
    B.subtype hB a c ℓ hℓ hcartan

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed logarithm has the same normalization in any
finite-dimensional Lie group charts for the original subgroup topology.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalBorel_logarithm_of_changeOfCharts
    {E₀ E₁ EG V G : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (B : Subgroup G)
    [ChartedSpace E₀ B] [LieGroup 𝓘(ℝ, E₀) ∞ B]
    [ChartedSpace E₁ B] [LieGroup 𝓘(ℝ, E₁) ∞ B]
    (hB₀ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, EG) ∞ B.subtype)
    (hB₁ : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, EG) ∞ B.subtype)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) (c : a ≃ₗ[ℝ] V)
    (ℓ : B →* Multiplicative V)
    (hℓ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, V) ∞ (fun x : B ↦ (ℓ x).toAdd))
    (hcartan : ∀ (Z : GroupLieAlgebra 𝓘(ℝ, E₀) B) (hZ : homLieHom B.subtype hB₀ Z ∈ a),
      mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, V) (fun x : B ↦ (ℓ x).toAdd) 1 Z =
        c ⟨homLieHom B.subtype hB₀ Z, hZ⟩) :
    ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, V) ∞ (fun x : B ↦ (ℓ x).toAdd) ∧
      ∀ (X : GroupLieAlgebra 𝓘(ℝ, E₁) B) (hX : homLieHom B.subtype hB₁ X ∈ a),
        mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, V) (fun x : B ↦ (ℓ x).toAdd) 1 X =
          c ⟨homLieHom B.subtype hB₁ X, hX⟩ := by
  let q := MonoidHom.id B
  have hforward : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) ∞ q :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom q continuous_id
  have hbackward : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₀) ∞ q :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom q continuous_id
  have hqd : IsLocalDiffeomorph 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) ∞ q := fun x ↦
    ⟨{ toPartialEquiv := PartialEquiv.refl B
       open_source := isOpen_univ
       open_target := isOpen_univ
       contMDiffOn_toFun := hforward.contMDiffOn
       contMDiffOn_invFun := hbackward.contMDiffOn }, Set.mem_univ x, fun _ _ ↦ rfl⟩
  exact originalBorel_logarithm_of_localDiffeomorph q Function.surjective_id hqd
    B.subtype hB₁ a c ℓ hℓ (fun Z hZ ↦ hcartan Z hZ)

/-- A logarithm valued in a real vector space is trivial on a finite
subgroup of its domain.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalBorel_logarithm_eq_one_on_finite
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    {M B : Subgroup G} [Finite M] (hMB : M ≤ B) (ℓ : B →* Multiplicative V)
    (x : M) : ℓ (Subgroup.inclusion hMB x) = 1 := by
  let f := ℓ.comp (Subgroup.inclusion hMB)
  have h : f = 1 := vectorCharacter_eq_of_finiteIndex_eqOn (⊥ : Subgroup M) f 1
    (fun y hy ↦ by rw [Subgroup.mem_bot.mp hy]; simp)
  exact DFunLike.congr_fun h x

end Langlands.RealCoveringGroups
