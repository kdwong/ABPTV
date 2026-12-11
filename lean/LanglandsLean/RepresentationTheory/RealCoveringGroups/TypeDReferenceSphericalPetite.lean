import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSimpleMatrixCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactPetiteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalReferenceCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalPetiteTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalPairedCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalProjectedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalQuarterReflection

/-! # Spherical petite types on the even orthogonal reference group -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule LieGroups Matrix
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeDDiagonalCartan isTriangularizable_typeDDiagonalCartan

variable {E V G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G] [TopologicalSpace G] [T2Space G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] {n : ℕ}

local notation "I" => 𝓘(ℝ, E)
local notation "Iₖ" => 𝓘(ℝ, V)
local notation "𝔤" => GroupLieAlgebra I G
local notation "J" => Fin (n + 2)
local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "B" => indefiniteDiagonal J J ℝ
local notation "emb" => Function.Embedding.refl J
local notation "A₀" => (typeDDiagonalCartan (ι := J))
local notation "Kₘ" => (Matrix.specialOrthogonalGroup J ℝ × Matrix.specialOrthogonalGroup J ℝ)
set_option quotPrecheck false in
local notation "U" => ↥(so J ℝ).toSubmodule
local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, U) 𝓘(ℝ, U)

local instance (priority := 2000) typeDReferenceMatrixTopology : TopologicalSpace M :=
  let m : NormedAddCommGroup M := inferInstance
  m.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance typeDReferenceFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)
local instance typeDReferenceKilling : IsKilling ℝ (typeD J ℝ) := by
  letI : Nontrivial J := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact isKilling_typeDMatrix

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7500000 in
set_option synthInstance.maxHeartbeats 240000 in
private theorem exists_typeDReference_cartan_coordinates
    [IsKilling ℝ 𝔤] (d : 𝔤 ≃ₗ⁅ℝ⁆ so' J J ℝ)
    (e : 𝔤 ≃ₗ⁅ℝ⁆ typeD J ℝ) (he : ∀ X, typeDEquivSo' J ℝ (e X) = d X)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (hmap : a.map e.toLieHom = A₀)
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) :
    ∃ (x : a ≃ₗ[ℝ] (J → ℝ)) (u : a.root ≃ (A₀).root),
      (∀ H : a, (d (H : 𝔤) : M) =
        Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb (x H))
          (orthogonalProductSplitDiagonal emb (x H))ᵀ 0) ∧
      (∀ H : a, mulAutDifferential θ hs hi (H : 𝔤) = -(H : 𝔤)) ∧
      ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H))) := by
  classical
  let eₐ : a ≃ₗ⁅ℝ⁆ A₀ := e.ofSubalgebras a A₀ hmap
  let y : a ≃ₗ[ℝ] (J → ℝ) := eₐ.toLinearEquiv.trans typeDDiagonalLinearEquiv.symm
  let x := y.trans (LinearEquiv.neg ℝ)
  have hx (H : a) : (d (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb (x H))
        (orthogonalProductSplitDiagonal emb (x H))ᵀ 0 := by
    as_aux_lemma =>
      have hy : typeDDiagonalLinearEquiv (y H) = eₐ H :=
        typeDDiagonalLinearEquiv.apply_symm_apply (eₐ H)
      have hae : (eₐ H : typeD J ℝ) = e H := e.ofSubalgebras_apply a A₀ hmap H
      have hY : (typeDDiagonalLinearEquiv (y H) : typeD J ℝ) = e H :=
        (congrArg (fun Y : A₀ ↦ (Y : typeD J ℝ)) hy).trans hae
      have hdY : typeDEquivSo' J ℝ (typeDDiagonalLinearEquiv (y H) : typeD J ℝ) = d H :=
        (congrArg (typeDEquivSo' J ℝ) hY).trans (he H)
      exact (congrArg (fun X : so' J J ℝ ↦ (X : M)) hdY).symm.trans
        (typeDEquivSo'_diagonalCartan (y H))
  have hneg (H : a) : mulAutDifferential θ hs hi (H : 𝔤) = -(H : 𝔤) := by
    as_aux_lemma =>
      apply d.injective
      apply Subtype.ext
      change (d (mulAutDifferential θ hs hi (H : 𝔤)) : M) = (d (-(H : 𝔤)) : M)
      rw [hθd, map_neg]
      change -(d (H : 𝔤) : M)ᵀ = -(d (H : 𝔤) : M)
      simp [hx, Matrix.fromBlocks_transpose]
  obtain ⟨u, hroot, _⟩ := exists_rootEquiv_of_lieEquiv_restrict e.symm A₀ a eₐ.symm
    (fun Y ↦ (e.ofSubalgebras_symm_apply a A₀ hmap Y).symm)
  have hu (α : a.root) (H : a) : α.1 H = (u α).1 (typeDDiagonalLinearEquiv (-(x H))) := by
    have hy : typeDDiagonalLinearEquiv (-(x H)) = eₐ H :=
      (congrArg typeDDiagonalLinearEquiv (neg_neg (y H))).trans
        (typeDDiagonalLinearEquiv.apply_symm_apply (eₐ H))
    calc
      α.1 H = α.1 (eₐ.symm (eₐ H)) := congrArg (fun Y : a ↦ α.1 Y) (eₐ.symm_apply_apply H).symm
      _ = (u α).1 (eₐ H) := (hroot α (eₐ H)).symm
      _ = (u α).1 (typeDDiagonalLinearEquiv (-(x H))) := congrArg (fun Y : A₀ ↦ (u α).1 Y) hy.symm
  exact ⟨x, u, hx, hneg, hu⟩

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The full spherical petite assertion on the actual even orthogonal
reference compact group, with the prescribed quarter-turn classes.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_typeDReference_sphericalPetite_with_quarter_turns
    [IsKilling ℝ 𝔤] (hn : 4 ≤ n + 2)
    (f : G →* Mˣ) (hf : ContMDiff I 𝓘(ℝ, M) ∞ f) (hfi : Function.Injective f)
    (hform : ∀ g, (f g : M)ᵀ * B * (f g : M) = B)
    (hdet : ∀ g, (f g : M).det = 1)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' J J ℝ)
    (hd : ∀ X, (d X : M) = matrixGroupLieDifferential f hf X)
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ)
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup Iₖ ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff Iₖ I ∞ (cartanFixedSubgroup θ).subtype)
    (c : ↥(cartanFixedSubgroup θ) ≃* Kₘ)
    (hc : ContMDiff Iₖ Iₘ ∞ c) (hci : ContMDiff Iₘ Iₖ ∞ c.symm)
    (hblock : ∀ k, (f k.val : M) = orthogonalProductBlockMatrix (c k)) :
    let e := d.trans (typeDEquivSo' J ℝ).symm
    let a := (A₀).comap e.toLieHom
    let : a.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv e A₀
    let : IsTriangularizable ℝ a 𝔤 := isTriangularizable_comap_lieEquiv e A₀
    let K := cartanFixedSubgroup θ
    let A := Subgroup.centralizer (exponentialSubgroup («M» := I) a.toSubmodule : Set G)
    Finite ↥(A ⊓ K) ∧
    (∀ H : a, mulAutDifferential θ hs hi (H : 𝔤) = -(H : 𝔤)) ∧
    ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤),
      (∀ α, IsNormalizedRootHom (IG := I) (IC := Iₖ) a K.subtype θ hs hi α (φ α)) →
      ∀ (γ : a.root → ℝ → K)
        (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := Iₖ) K.subtype (φ α) (γ α)),
        let N : Subgroup G := K ⊓ Subgroup.normalizer (A : Set G)
        let P := IsKilling.rootSystem a
        let Z := fun α ↦ rootCompactGenerator («I» := Iₖ) (γ α) (hγ α).2.1
        ∃ (b : P.Base) (w : N ⧸ A.subgroupOf N ≃* P.weylGroup) (v : a.root → N),
          (∀ α, (v α).val = (γ α (Real.pi / 2)).val) ∧
          (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx P α) ∧
          SphericalPetiteClassification («I» := Iₖ) P b A K Z w := by
  classical
  intro e a _ _ K A
  letI : Subsingleton {i : J // i ∉ Set.range emb} :=
    ⟨fun i _ ↦ (i.property (Set.mem_range_self i.val)).elim⟩
  have hmap : a.map e.toLieHom = A₀ := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hX
      refine ⟨e.symm X, ?_, e.apply_symm_apply X⟩
      change e (e.symm X) ∈ A₀
      rwa [e.apply_symm_apply]
  have he (X : 𝔤) : typeDEquivSo' J ℝ (e X) = d X := (typeDEquivSo' J ℝ).apply_symm_apply (d X)
  obtain ⟨x, u, hx, hneg, hu⟩ := exists_typeDReference_cartan_coordinates d e he a hmap θ hs hi hθd
  obtain ⟨hmem, hdir, hfinite⟩ :=
    orthogonalReferenceCartan_preimage_and_finite emb f hf hfi hform hdet d hd a x hx
      K c.toMonoidHom hblock
  letI := hfinite
  refine ⟨hfinite, hneg, ?_⟩
  as_aux_lemma =>
    intro φ hφ γ hγ N P Z
    let c₀ : K ≃ₘ⟮Iₖ, Iₘ⟯ Kₘ :=
      { toEquiv := c.toEquiv, contMDiff_toFun := hc, contMDiff_invFun := hci }
    have hcLocal : IsLocalDiffeomorph Iₖ Iₘ ∞ c := c₀.isLocalDiffeomorph
    have hck : c.toMonoidHom.ker ≤ Subgroup.center ↥K := by
      rw [c.toMonoidHom.ker_eq_bot_iff.mpr c.injective]
      exact bot_le
    let η (α : a.root) := c ∘ γ α
    have hη₀ (α : a.root) : η α 0 = 1 := by
      change c (γ α 0) = 1
      rw [(hγ α).2.1, map_one]
    have hExp (α : a.root) (t : ℝ) : (f (γ α t).val : M) =
        NormedSpace.exp (d (t • normalizedRootGenerator (φ α)) : M) := by
      as_aux_lemma =>
        have hγExp := oneParameter_eq_lieGroupExp (hK.comp (hγ α).1)
          (show K.subtype (γ α 0) = 1 by rw [(hγ α).2.1, map_one])
          (fun s t ↦ (congrArg K.subtype ((hγ α).2.2.1 s t)).trans (map_mul K.subtype _ _)) t
        change (γ α t).val = lieGroupExp («I» := I)
          (t • mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ K.subtype (γ α s)) 0 (1 : ℝ)) at hγExp
        rw [(hγ α).2.2.2] at hγExp
        rw [hγExp, lieGroupExp_naturality f hf, units_val_lieGroupExp]
        exact congrArg NormedSpace.exp (hd _).symm
    have hηExp (α : a.root) (t : ℝ) : orthogonalProductBlockMatrix (η α t) =
        NormedSpace.exp (d (t • normalizedRootGenerator (φ α)) : M) :=
      (hblock (γ α t)).symm.trans (hExp α t)
    obtain ⟨q₀, _, _⟩ := exists_typeA_planeIndexEquiv (0 : J) (1 : J) Fin.zero_ne_one
    obtain ⟨hPaired, hReference⟩ :=
      typeD_projectedCurves_and_reference_planes K.subtype a θ hs hi hneg
        φ hφ d hθd x hx u hu q₀ η hηExp
    obtain ⟨basis, hbasis, hRootsD⟩ := exists_rootSetD_of_typeD_pairedRootWeights a x u hu
    obtain ⟨b, idx, hCartan, hSimple⟩ :=
      exists_typeD_base_with_signed_reflections (P := P)
        (le_trans (by decide : 3 ≤ 4) hn) basis hRootsD
    let Zₘ (α : a.root) := rootCompactGenerator («I» := Iₘ) (η α) (hη₀ α)
    have hZ : IsStandardOrthogonalGeneratorFamily («U» := Fin (Fintype.card J - 2))
        (V := Fin (Fintype.card J - 2)) Zₘ := isStandardOrthogonalGeneratorFamily_of_curves η hη₀
      (fun α ↦ by
        obtain ⟨q, ε, hε, hq⟩ := hPaired α
        exact Or.inl ⟨q, q, ε, hε, hq⟩)
    have hRef (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
        ∃ α, Zₘ α = orthogonalPairedPlaneGenerator q₀ q₀ ε ∨
          Zₘ α = -orthogonalPairedPlaneGenerator q₀ q₀ ε := by
      obtain ⟨α, hα⟩ := hReference ε hε
      exact ⟨α, rootCompactGenerator_eq_or_neg_of_eq_or_reverse (η α)
        (orthogonalPairedPlaneRotation q₀ q₀ ε) (hη₀ α)
        (orthogonalPairedPlaneRotation_zero q₀ q₀ ε)
        (contMDiff_orthogonalPairedPlaneRotation q₀ q₀ ε) hα⟩
    obtain ⟨w', hw', hForward, hReverse⟩ :=
      exists_typeD_compactSpherical_petite_iff_and_individual P b hn idx hCartan Zₘ hZ q₀ q₀ hRef
    let wₘ := (typeD_splitWeylEquiv («J» := J)).trans
      (evenSignedPermutationWeylEquiv_of_rootSetD P basis hRootsD)
    have hw (i : b.support) : wₘ ((typeD_splitWeylEquiv («J» := J)).symm
        (typeDStandardSimpleReflection n (idx i))) = RootPairing.weylGroup.ofIdx P i := by
      simpa only [wₘ, MulEquiv.trans_apply, MulEquiv.apply_symm_apply] using hSimple i
    have hSame : w'.symm = wₘ.symm := by
      apply weylMulEquiv_eq_of_simple_reflections P b
      intro i
      exact (w'.symm_apply_eq.mpr (hw' i).symm).trans (wₘ.symm_apply_eq.mpr (hw i).symm).symm
    have hSame' : w' = wₘ := congrArg MulEquiv.symm hSame
    rw [hSame'] at hForward hReverse
    have hDZₘ : (fun α ↦ homLieDifferential («I» := Iₖ) («J» := Iₘ) c.toMonoidHom (Z α)) = Zₘ :=
      funext fun α ↦ (rootCompactGenerator_comp_monoidHom c.toMonoidHom hc (γ α)
        (hγ α).1 (hγ α).2.1).symm
    obtain ⟨q, hq, hclasses, hindividual⟩ :=
      exists_orthogonalSphericalPetite_eq_and_individual_of_comparison
        («I» := Iₖ) (I₀ := Iₘ) P b A K emb f hmem hdir c.toMonoidHom c.surjective
        hcLocal hck hblock (typeD_splitWeylAction («J» := J))
        (fun z ↦ typeD_splitWeylAction_mem_ker_iff_cartan z) wₘ Z
        (fun τ hτ hi hl hn ↦ hForward τ hτ hi (by rw [hDZₘ] at hl; exact hl) hn)
        (fun X _ _ ρ hi hp ↦ by
          let := hi
          rw [hDZₘ]
          exact (hReverse X ρ).mp hp)
    obtain ⟨v, hv, hwv⟩ := exists_typeD_liftedQuarter_reflection_of_exponential
      K.subtype a θ hs hi hneg φ hφ d x hx A K f hmem hdir c.toMonoidHom hblock
      (fun α ↦ γ α (Real.pi / 2)) (fun α ↦ hExp α (Real.pi / 2)) q hq basis hbasis hRootsD
    exact ⟨b, q.trans wₘ, v, hv, hwv, hclasses, hindividual⟩

end Langlands.RealCoveringGroups
