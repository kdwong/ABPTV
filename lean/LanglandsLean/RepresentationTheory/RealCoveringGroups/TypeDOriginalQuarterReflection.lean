import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerQuotients
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalQuarterCartanAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSplitNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSignedWeyl

/-! # The prescribed quarter turns on the split even orthogonal graph -/

noncomputable section

open Matrix LieAlgebra LieAlgebra.Orthogonal LieModule Module RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E X G V H K S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [Group G] [TopologicalSpace G] [ChartedSpace X G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {IK : ModelWithCorners ℝ V H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup IK ∞ K] [CompactSpace K]
  [Group S] {n : ℕ}

local notation "𝔤" => GroupLieAlgebra I G
local notation "J" => Fin (n + 2)
local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "emb" => (Function.Embedding.refl J)
local notation "Kₘ" => (Matrix.specialOrthogonalGroup J ℝ × Matrix.specialOrthogonalGroup J ℝ)
local notation "Nₘ" => orthogonalProductSplitNormalizer emb
set_option quotPrecheck false in
local notation "Dₘ" => (typeD_splitWeylAction («J» := J)).ker

local instance typeDQuarterAmbientFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)
local instance typeDQuarterAmbientRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The normalizer class of a prescribed lifted quarter turn is its
root reflection under the even signed permutation identification.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeD_liftedQuarter_reflection_of_exponential
    [IsKilling ℝ 𝔤] (i : K →* G) (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a 𝔤]
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := IK) a i θ hθ hθi α (φ α))
    (D : 𝔤 ≃ₗ⁅ℝ⁆ so' J J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (D (X : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb (x X))
        (orthogonalProductSplitDiagonal emb (x X))ᵀ 0)
    (A L : Subgroup S) (f : S →* Mˣ)
    (hmem : ∀ g : S, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices emb)
    (hdir : ∀ t : J → ℝ, ∃ g : A, (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal emb t)
    (c : L →* Kₘ) (hblock : ∀ z : L, (f z.val : M) = orthogonalProductBlockMatrix (c z))
    (k : a.root → L)
    (hExp : ∀ α, (f (k α).val : M) =
      NormedSpace.exp (D ((Real.pi / 2) • normalizedRootGenerator (φ α)) : M)) :
    let N : Subgroup S := L ⊓ Subgroup.normalizer (A : Set S)
    ∀ (q : N ⧸ A.subgroupOf N ≃* Nₘ ⧸ Dₘ),
      (∀ (g : N) (v : Nₘ), c (Subgroup.inclusion inf_le_left g) = v.val →
        q (QuotientGroup.mk g) = QuotientGroup.mk v) →
      let P := IsKilling.rootSystem a
      ∀ (b : Basis J ℝ (Dual ℝ a)), (∀ j X, b j X = x X j) →
        ∀ hroots : Set.range P.root = Langlands.RootData.rootSetD b,
          let v := (typeD_splitWeylEquiv («J» := J)).trans
            (evenSignedPermutationWeylEquiv_of_rootSetD P b hroots)
          ∃ z : a.root → N, (∀ α, (z α).val = (k α).val) ∧
            ∀ α, (q.trans v) (QuotientGroup.mk (z α)) = RootPairing.weylGroup.ofIdx P α := by
  classical
  intro N q hq P b hb hroots v
  let d : 𝔤 →ₗ⁅ℝ⁆ M := (so' J J ℝ).incl.comp D.toLieHom
  let : CompleteSpace M := FiniteDimensional.complete ℝ _
  have hQuarter (α : a.root) (X : a) :
      orthogonalProductBlockMatrix (c (k α)) * (D (X : 𝔤) : M) =
        (D (P.coreflection α X : a) : M) * orthogonalProductBlockMatrix (c (k α)) := by
    rw [← hblock, hExp]
    exact cartan_root_hom_exp_quarter_intertwines a (mulAutDifferential θ hθ hθi) hneg
      α (φ α) (hφ α).2.1 (hφ α).2.2.2.1 (hφ α).2.2.2.2.2 d X
  have hnorm (α : a.root) :
      ∃ v₀ : Nₘ, v₀.val = c (k α) ∧
        ∀ X : a, signedCoordinateRepresentation (orthogonalProductSplitWeylAction emb v₀) (x X) =
          x (P.coreflection α X) :=
    exists_orthogonalSplitNormalizer_of_cartan_intertwines emb x
      (P.coreflection α).toLinearMap (c (k α)) (fun X ↦ by
        simpa only [hx, LinearEquiv.coe_coe] using hQuarter α X)
  choose v₀ hv₀ hact using hnorm
  let z (α : a.root) : N := ⟨(k α).val, (k α).property, by
    apply (mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage
      emb A f hmem hdir (k α).val (c (k α)) (hblock (k α))).mpr
    rw [← hv₀ α]
    exact (v₀ α).property⟩
  refine ⟨z, fun _ ↦ rfl, fun α ↦ ?_⟩
  have he := hq (z α) (v₀ α) (hv₀ α).symm
  rw [MulEquiv.trans_apply, he]
  change evenSignedPermutationWeylEquiv_of_rootSetD P b hroots
    (typeD_splitWeylAction (v₀ α)) = _
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  rw [evenSignedPermutationWeylEquiv_of_rootSetD_weight]
  exact signedBasisLinearEquiv_eq_rootReflection_of_coreflection P α b
    (orthogonalProductSplitWeylAction emb (v₀ α)) x hb (hact α) rfl

end Langlands.RealCoveringGroups
