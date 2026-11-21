import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceRootRotations

/-! # The prescribed compact curves in a product group -/

noncomputable section

open LieAlgebra LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance referenceProductRotationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

section Projection

variable {E F U V G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group H] [TopologicalSpace H] [T2Space H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
  (K : Subgroup G) (L : Subgroup H)
  [ChartedSpace U K] [LieGroup 𝓘(ℝ, U) ∞ K]
  [ChartedSpace V L] [LieGroup 𝓘(ℝ, V) ∞ L]
  [ChartedSpace (ModelProd U V) ↥(K.prod L)]
  [LieGroup (𝓘(ℝ, U).prod 𝓘(ℝ, V)) ∞ ↥(K.prod L)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Iₖ" => 𝓘(ℝ, U)
local notation "Jₖ" => 𝓘(ℝ, V)
local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔥" => GroupLieAlgebra J H
local notation "𝔭" => GroupLieAlgebra (ModelWithCorners.prod I J) (G × H)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Projection of an actual product rotation gives the two exact ambient
generators. A projection with zero generator is the constant identity curve.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem normalizedRootRotation_prod_projections
    (hK : ContMDiff Iₖ I ∞ K.subtype) (hL : ContMDiff Jₖ J ∞ L.subtype)
    (he : ContMDiff ((Iₖ).prod Jₖ) ((Iₖ).prod Jₖ) ∞ (K.prodEquiv L))
    (φ : 𝔰 →ₗ⁅ℝ⁆ 𝔭) (γ : ℝ → ↥(K.prod L))
    (hγ : IsNormalizedRootRotation (IG := (I).prod J) (IK := (Iₖ).prod Jₖ)
      (K.prod L).subtype φ γ) :
    let ψ := (productSourceLieHom («I» := I) («J» := J)).comp φ
    let χ := (productTargetLieHom («I» := I) («J» := J)).comp φ
    let γ₁ := fun t ↦ ((K.prodEquiv L) (γ t)).1
    let γ₂ := fun t ↦ ((K.prodEquiv L) (γ t)).2
    IsNormalizedRootRotation (IG := I) (IK := Iₖ) K.subtype ψ γ₁ ∧
    IsNormalizedRootRotation (IG := J) (IK := Jₖ) L.subtype χ γ₂ ∧
    (normalizedRootGenerator ψ = 0 → ∀ t, γ₁ t = 1) ∧
    (normalizedRootGenerator χ = 0 → ∀ t, γ₂ t = 1) := by
  intro ψ χ γ₁ γ₂
  let e := K.prodEquiv L
  have hs : ContMDiff ((Iₖ).prod Jₖ) ((I).prod J) ∞ (K.prod L).subtype :=
    ((hK.comp contMDiff_fst).prodMk (hL.comp contMDiff_snd)).comp he
  let δ := fun t ↦ (K.prod L).subtype (γ t)
  have hd : ContMDiff 𝓘(ℝ, ℝ) ((I).prod J) ∞ δ := hs.comp hγ.1
  have hδ₀ : δ 0 = 1 := by simp only [δ, hγ.2.1, map_one]
  have h₁ : ContMDiff 𝓘(ℝ, ℝ) Iₖ ∞ γ₁ := contMDiff_fst.comp (he.comp hγ.1)
  have h₂ : ContMDiff 𝓘(ℝ, ℝ) Jₖ ∞ γ₂ := contMDiff_snd.comp (he.comp hγ.1)
  have h₁₀ : γ₁ 0 = 1 := by simp only [γ₁, hγ.2.1, map_one, Prod.fst_one]
  have h₂₀ : γ₂ 0 = 1 := by simp only [γ₂, hγ.2.1, map_one, Prod.snd_one]
  have h₁m (s t : ℝ) : γ₁ (s + t) = γ₁ s * γ₁ t := by
    simp only [γ₁, hγ.2.2.1, map_mul, Prod.fst_mul]
  have h₂m (s t : ℝ) : γ₂ (s + t) = γ₂ s * γ₂ t := by
    simp only [γ₂, hγ.2.2.1, map_mul, Prod.snd_mul]
  have h₁d : mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ K.subtype (γ₁ t)) 0 (1 : ℝ) =
      normalizedRootGenerator ψ := by
    have h := mfderiv_comp_apply_of_eq («I» := 𝓘(ℝ, ℝ)) (I' := (I).prod J) (I'' := I)
      (0 : ℝ) ((contMDiff_fst («I» := I) («J» := J) (n := ∞)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp)) hδ₀ (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ K.subtype (γ₁ t)) 0 (1 : ℝ) =
      productSourceLieHom («I» := I) («J» := J) (mfderiv 𝓘(ℝ, ℝ) ((I).prod J) δ 0 (1 : ℝ)) at h
    rw [hγ.2.2.2] at h
    exact h
  have h₂d : mfderiv 𝓘(ℝ, ℝ) J (fun t ↦ L.subtype (γ₂ t)) 0 (1 : ℝ) =
      normalizedRootGenerator χ := by
    have h := mfderiv_comp_apply_of_eq («I» := 𝓘(ℝ, ℝ)) (I' := (I).prod J) (I'' := J)
      (0 : ℝ) ((contMDiff_snd («I» := I) («J» := J) (n := ∞)).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp)) hδ₀ (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) J (fun t ↦ L.subtype (γ₂ t)) 0 (1 : ℝ) =
      productTargetLieHom («I» := I) («J» := J) (mfderiv 𝓘(ℝ, ℝ) ((I).prod J) δ 0 (1 : ℝ)) at h
    rw [hγ.2.2.2] at h
    exact h
  refine ⟨⟨h₁, h₁₀, h₁m, h₁d⟩, ⟨h₂, h₂₀, h₂m, h₂d⟩, ?_, ?_⟩
  · intro hz t
    apply Subtype.ext
    have ht := oneParameter_eq_lieGroupExp (hK.comp h₁)
      (show K.subtype (γ₁ 0) = 1 by rw [h₁₀, map_one])
      (fun s u ↦ by
        change K.subtype (γ₁ (s + u)) = K.subtype (γ₁ s) * K.subtype (γ₁ u)
        rw [h₁m, map_mul]) t
    change (γ₁ t).val = lieGroupExp («I» := I)
      (t • mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ K.subtype (γ₁ s)) 0 (1 : ℝ)) at ht
    rw [h₁d, hz, smul_zero, lieGroupExp_zero] at ht
    exact ht
  · intro hz t
    apply Subtype.ext
    have ht := oneParameter_eq_lieGroupExp (hL.comp h₂)
      (show L.subtype (γ₂ 0) = 1 by rw [h₂₀, map_one])
      (fun s u ↦ by
        change L.subtype (γ₂ (s + u)) = L.subtype (γ₂ s) * L.subtype (γ₂ u)
        rw [h₂m, map_mul]) t
    change (γ₂ t).val = lieGroupExp («I» := J)
      (t • mfderiv 𝓘(ℝ, ℝ) J (fun s ↦ L.subtype (γ₂ s)) 0 (1 : ℝ)) at ht
    rw [h₂d, hz, smul_zero, lieGroupExp_zero] at ht
    exact ht

end Projection

end Langlands.RealCoveringGroups
