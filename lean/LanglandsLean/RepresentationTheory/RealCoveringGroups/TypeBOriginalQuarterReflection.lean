import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRootWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalQuarterCartanAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalRootProjectionExp
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients

/-! # Prescribed root reflections in the original type B compact quotient -/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal LieModule Module RootPairing
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan

variable {E X G F Y H C Z K K' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace Y]
  {I₀ : ModelWithCorners ℝ F Y}
  [Group H] [TopologicalSpace H] [ChartedSpace Y H] [LieGroup I₀ ∞ H]
  [BoundarylessManifold I₀ H] [T2Space H]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [TopologicalSpace Z]
  {IK : ModelWithCorners ℝ C Z}
  [Group K] [TopologicalSpace K] [ChartedSpace Z K] [LieGroup IK ∞ K] [CompactSpace K]
  [Group K'] {n : ℕ}

local notation "𝔤" => GroupLieAlgebra I G
local notation "Jᵦ" => Fin (n + 1)
local notation "Tᵦ" => Unit ⊕ Jᵦ
local notation "Mᵦ" => Matrix (Tᵦ ⊕ Jᵦ) (Tᵦ ⊕ Jᵦ) ℝ
local notation "Aᵦ" => (typeBDiagonalCartan : LieSubalgebra ℝ (typeB Jᵦ ℝ))
local notation "eᵦ" => (Function.Embedding.inr : Jᵦ ↪ Tᵦ)
local notation "Kᵦ" => (Matrix.specialOrthogonalGroup Tᵦ ℝ × Matrix.specialOrthogonalGroup Jᵦ ℝ)

local instance typeBQuarterAmbientFinite : FiniteDimensional ℝ 𝔤 := by
  change FiniteDimensional ℝ E
  infer_instance

local instance typeBQuarterAmbientRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance (priority := 2000) typeBQuarterMatrixTopology : TopologicalSpace Mᵦ :=
  let N : NormedAddCommGroup Mᵦ := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance typeBQuarterMatrixComplete : CompleteSpace Mᵦ := FiniteDimensional.complete ℝ _

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- For any basis compatible with the given paired split coordinates,
the signed Weyl identification sends the prescribed quarter turns to
their root reflections.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem exists_typeB_prescribedQuarter_reflection_of_projection
    [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵦ ℝ)]
    (i : K →* G) (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := IK) a i θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K)
    (hr : ∀ α, IsNormalizedRootRotation (IG := I) (IK := IK) i (φ α) (γ α))
    (D : 𝔤 ≃ₗ⁅ℝ⁆ so' Tᵦ Jᵦ ℝ) (x : a ≃ₗ[ℝ] (Jᵦ → ℝ))
    (hx : ∀ X : a, (D (X : 𝔤) : Mᵦ) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal eᵦ (x X))
        (orthogonalProductSplitDiagonal eᵦ (x X))ᵀ 0)
    (p : H →* G) (hp : ContMDiff I₀ I ∞ p) (hpi : Function.Injective p)
    (hps : Function.Surjective (LieGroups.homLieDifferential (I := I₀) (J := I) p))
    (f : H →* Mᵦˣ) (hf : ContMDiff I₀ 𝓘(ℝ, Mᵦ) ∞ f)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      (D (LieGroups.homLieDifferential (I := I₀) (J := I) p X) : Mᵦ))
    (A : Subgroup H)
    (hmem : ∀ g : H, g ∈ A ↔ (f g : Mᵦ) ∈ orthogonalSplitCartanMatrices eᵦ)
    (hdir : ∀ t : Jᵦ → ℝ, ∃ g : A, (f g.val : Mᵦ).toBlocks₁₂ = orthogonalProductSplitDiagonal eᵦ t)
    (j : K' →* H) (c : K' →* Kᵦ)
    (hblock : ∀ k : K', (f (j k) : Mᵦ) = orthogonalProductBlockMatrix (c k))
    (k : a.root → K') (hk : ∀ α, p (j (k α)) = i (γ α (Real.pi / 2))) :
    let L := j.range ⊓ Subgroup.normalizer (A : Set H)
    ∀ (q : L ⧸ A.subgroupOf L ≃* SignedPermutation Jᵦ),
      (∀ (g : L) (v : orthogonalProductSplitNormalizer eᵦ) (k' : K'),
        j k' = g.val → c k' = v.val →
        q (QuotientGroup.mk g) = orthogonalProductSplitWeylAction eᵦ v) →
      let P := IsKilling.rootSystem a
      ∀ (b : Basis Jᵦ ℝ (Dual ℝ a)), (∀ i X, b i X = x X i) →
        ∀ hroots : Set.range P.root = Langlands.RootData.rootSetB b,
          ∃ v : a.root → L, (∀ α, (v α).val = j (k α)) ∧
            ∀ α, (q.trans (signedPermutationWeylEquiv_of_rootSetB P b hroots))
              (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx P α := by
  classical
  intro L q hq P b hb hroots
  let w := signedPermutationWeylEquiv_of_rootSetB P b hroots
  let d : 𝔤 →ₗ⁅ℝ⁆ Mᵦ := (so' Tᵦ Jᵦ ℝ).incl.comp D.toLieHom
  let t : ℝ := Real.pi / 2
  have matrixQuarter (α : a.root) (X : a) :
      orthogonalProductBlockMatrix (c (k α)) * (D (X : 𝔤) : Mᵦ) =
        (D (P.coreflection α X : a) : Mᵦ) * orthogonalProductBlockMatrix (c (k α)) := by
    have hm := (hr α).matrix_eq_exp_of_injective_projection (hφ α).1 p hp hpi hps f hf d hd t
      (j (k α)) (hk α)
    rw [hblock] at hm
    rw [hm]
    exact cartan_root_hom_exp_quarter_intertwines a (mulAutDifferential θ hθ hθi) hneg
      α (φ α) (hφ α).2.1 (hφ α).2.2.2.1 (hφ α).2.2.2.2.2 d X
  have normalize (α : a.root) :
      ∃ v : orthogonalProductSplitNormalizer eᵦ, v.val = c (k α) ∧
        ∀ X : a, signedCoordinateRepresentation (orthogonalProductSplitWeylAction eᵦ v) (x X) =
          x (P.coreflection α X) :=
    exists_orthogonalSplitNormalizer_of_cartan_intertwines eᵦ x
      (P.coreflection α).toLinearMap (c (k α)) (fun X ↦ by
        simpa only [hx, LinearEquiv.coe_coe] using matrixQuarter α X)
  choose v₀ hv₀ hact using normalize
  have hn (α : a.root) : j (k α) ∈ Subgroup.normalizer (A : Set H) := by
    apply (mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage
      eᵦ A f hmem hdir (j (k α)) (c (k α)) (hblock (k α))).mpr
    rw [← hv₀ α]
    exact (v₀ α).property
  let v (α : a.root) : L := ⟨j (k α), ⟨⟨k α, rfl⟩, hn α⟩⟩
  refine ⟨v, fun _ ↦ rfl, fun α ↦ ?_⟩
  let s := orthogonalProductSplitWeylAction eᵦ (v₀ α)
  have he : q (QuotientGroup.mk (v α)) = s :=
    hq (v α) (v₀ α) (k α) rfl (hv₀ α).symm
  change w (q (QuotientGroup.mk (v α))) = RootPairing.weylGroup.ofIdx P α
  rw [he]
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  rw [signedPermutationWeylEquiv_of_rootSetB_weight]
  exact signedBasisLinearEquiv_eq_rootReflection_of_coreflection P α b s x hb (hact α) rfl

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- In the paired type B realization, the compact Weyl quotient
identification sends the quarter turn of each prescribed root rotation
to the reflection in that root.

Blueprint: unitary_shimura.orthogonal_quarter_turn_weyl
-/
theorem exists_typeB_prescribedQuarter_weylEquiv_of_projection
    [IsKilling ℝ 𝔤] [IsKilling ℝ (typeB Jᵦ ℝ)]
    (i : K →* G) (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := IK) a i θ hθ hθi α (φ α))
    (γ : a.root → ℝ → K)
    (hr : ∀ α, IsNormalizedRootRotation (IG := I) (IK := IK) i (φ α) (γ α))
    (D : 𝔤 ≃ₗ⁅ℝ⁆ so' Tᵦ Jᵦ ℝ) (x : a ≃ₗ[ℝ] (Jᵦ → ℝ))
    (hx : ∀ X : a, (D (X : 𝔤) : Mᵦ) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal eᵦ (x X))
        (orthogonalProductSplitDiagonal eᵦ (x X))ᵀ 0)
    (u : a.root ≃ (Aᵦ).root)
    (hu : ∀ (α : a.root) (X : a), α.1 X = (u α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (p : H →* G) (hp : ContMDiff I₀ I ∞ p) (hpi : Function.Injective p)
    (hps : Function.Surjective (LieGroups.homLieDifferential (I := I₀) (J := I) p))
    (f : H →* Mᵦˣ) (hf : ContMDiff I₀ 𝓘(ℝ, Mᵦ) ∞ f)
    (hd : ∀ X, matrixGroupLieDifferential f hf X =
      (D (LieGroups.homLieDifferential (I := I₀) (J := I) p X) : Mᵦ))
    (A : Subgroup H)
    (hmem : ∀ g : H, g ∈ A ↔ (f g : Mᵦ) ∈ orthogonalSplitCartanMatrices eᵦ)
    (hdir : ∀ t : Jᵦ → ℝ, ∃ g : A, (f g.val : Mᵦ).toBlocks₁₂ = orthogonalProductSplitDiagonal eᵦ t)
    (j : K' →* H) (c : K' →* Kᵦ)
    (hblock : ∀ k : K', (f (j k) : Mᵦ) = orthogonalProductBlockMatrix (c k))
    (k : a.root → K') (hk : ∀ α, p (j (k α)) = i (γ α (Real.pi / 2))) :
    let L := j.range ⊓ Subgroup.normalizer (A : Set H)
    ∀ (q : L ⧸ A.subgroupOf L ≃* SignedPermutation Jᵦ),
      (∀ (g : L) (v : orthogonalProductSplitNormalizer eᵦ) (k' : K'),
        j k' = g.val → c k' = v.val →
        q (QuotientGroup.mk g) = orthogonalProductSplitWeylAction eᵦ v) →
      let P := IsKilling.rootSystem a
      ∃ (w : SignedPermutation Jᵦ ≃* P.weylGroup) (v : a.root → L),
        (∀ α, (v α).val = j (k α)) ∧
        ∀ α, (q.trans w) (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx P α := by
  intro L q hq P
  obtain ⟨b, hb, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x u hu
  obtain ⟨v, hv, hw⟩ :=
    exists_typeB_prescribedQuarter_reflection_of_projection
      i a θ hθ hθi hneg φ hφ γ hr D x hx p hp hpi hps f hf hd A hmem hdir j c hblock k hk
      q hq b hb hroots
  exact ⟨signedPermutationWeylEquiv_of_rootSetB P b hroots, v, hv, hw⟩

end Langlands.RealCoveringGroups
