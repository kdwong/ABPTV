import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling
import LanglandsLean.AlgebraicGroups.RootData.RecognizeTypeBRootSet
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCompactPetiteFromCurves
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactPetiteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPairedLieCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalReferenceCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSphericalPetiteTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalProjectedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection

/-! # Spherical petite types on the odd orthogonal reference group -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule LieGroups Matrix
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan

variable {E V G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G] [TopologicalSpace G] [T2Space G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] {n : ℕ}

local notation "I" => 𝓘(ℝ, E)
local notation "Iₖ" => 𝓘(ℝ, V)
local notation "𝔤" => GroupLieAlgebra I G
local notation "J" => Fin (n + 2)
local notation "T" => Unit ⊕ J
local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "B" => indefiniteDiagonal T J ℝ
local notation "emb" => (Function.Embedding.inr : J ↪ T)
local notation "A₀" => (typeBDiagonalCartan (ι := J))
local notation "Kₘ" => (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ)
set_option quotPrecheck false in
local notation "Iₘ" => 𝓘(ℝ, ↥(so T ℝ).toSubmodule).prod 𝓘(ℝ, ↥(so J ℝ).toSubmodule)

local instance (priority := 2000) typeBReferenceMatrixTopology : TopologicalSpace M :=
  let m : NormedAddCommGroup M := inferInstance
  m.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance typeBReferenceFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)
local instance typeBReferenceKilling : IsKilling ℝ (typeB J ℝ) := isKilling_typeB

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The full spherical petite assertion on the actual odd orthogonal
reference compact group, with the prescribed quarter-turn classes.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_typeBReference_sphericalPetite_with_quarter_turns
    [IsKilling ℝ 𝔤]
    (f : G →* Mˣ) (hf : ContMDiff I 𝓘(ℝ, M) ∞ f) (hfi : Function.Injective f)
    (hform : ∀ g, (f g : M)ᵀ * B * (f g : M) = B)
    (hdet : ∀ g, (f g : M).det = 1)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd : ∀ X, (d X : M) = matrixGroupLieDifferential f hf X)
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ)
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup Iₖ ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff Iₖ I ∞ (cartanFixedSubgroup θ).subtype)
    (c : ↥(cartanFixedSubgroup θ) ≃* Kₘ)
    (hc : ContMDiff Iₖ Iₘ ∞ c) (hci : ContMDiff Iₘ Iₖ ∞ c.symm)
    (hblock : ∀ k, (f k.val : M) = orthogonalProductBlockMatrix (c k)) :
    let e := d.trans (typeBEquivSo' J ℝ).symm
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
  letI : Subsingleton {i : T // i ∉ Set.range emb} := by
    constructor
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    apply Subtype.ext
    rcases i with ⟨⟩ | i
    · rcases j with ⟨⟩ | j
      · rfl
      · exact (hj ⟨j, rfl⟩).elim
    · exact (hi ⟨i, rfl⟩).elim
  have hmap : a.map e.toLieHom = A₀ := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hX
      refine ⟨e.symm X, ?_, e.apply_symm_apply X⟩
      change e (e.symm X) ∈ A₀
      rwa [e.apply_symm_apply]
  let eₐ : a ≃ₗ⁅ℝ⁆ A₀ := e.ofSubalgebras a A₀ hmap
  let y : a ≃ₗ[ℝ] (J → ℝ) := eₐ.toLinearEquiv.trans typeBDiagonalLinearEquiv.symm
  let x := y.trans (LinearEquiv.neg ℝ)
  have hx (H : a) : (d (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb (x H))
        (orthogonalProductSplitDiagonal emb (x H))ᵀ 0 := by
    have h := typeBEquivSo'_diagonalCartan (y H)
    have hy : typeBDiagonalLinearEquiv (y H) = eₐ H :=
      typeBDiagonalLinearEquiv.apply_symm_apply (eₐ H)
    rw [hy] at h
    change (typeBEquivSo' J ℝ ((typeBEquivSo' J ℝ).symm (d (H : 𝔤))) : M) = _ at h
    rw [LieEquiv.apply_symm_apply] at h
    exact h
  have hneg (H : a) : mulAutDifferential θ hs hi (H : 𝔤) = -(H : 𝔤) := by
    apply d.injective
    apply Subtype.ext
    change (d (mulAutDifferential θ hs hi (H : 𝔤)) : M) = (d (-(H : 𝔤)) : M)
    rw [hθd, map_neg]
    change -(d (H : 𝔤) : M)ᵀ = -(d (H : 𝔤) : M)
    simp [hx, Matrix.fromBlocks_transpose]
  obtain ⟨u₀, hroot, _⟩ := exists_rootEquiv_comap_lieEquiv e A₀
  let u := u₀.symm
  have hu (α : a.root) (H : a) : α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H))) := by
    have h := hroot (u₀.symm α) H
    rw [u₀.apply_symm_apply] at h
    have hy : typeBDiagonalLinearEquiv (-(x H)) = eₐ H := by
      change typeBDiagonalLinearEquiv (-(-(y H))) = _
      rw [neg_neg]
      exact typeBDiagonalLinearEquiv.apply_symm_apply (eₐ H)
    rw [hy]
    exact h
  obtain ⟨hmem, hdir, hfinite⟩ :=
    orthogonalReferenceCartan_preimage_and_finite emb f hf hfi hform hdet d hd a x hx
      K c.toMonoidHom hblock
  letI := hfinite
  refine ⟨hfinite, hneg, ?_⟩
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
  let idG := MonoidHom.id G
  have hid (X : 𝔤) : homLieDifferential («I» := I) («J» := I) idG X = X :=
    DFunLike.congr_fun (homLieDifferential_id («I» := I) (G := G)) X
  have hidS : Function.Surjective (homLieDifferential («I» := I) («J» := I) idG) :=
    fun X ↦ ⟨X, hid X⟩
  have hDf (X : 𝔤) : matrixGroupLieDifferential f hf X =
      (d (homLieDifferential («I» := I) («J» := I) idG X) : M) := by
    rw [hid]
    exact (hd X).symm
  let q₀ : Fin 2 ⊕ Fin n ≃ J := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  have hcurves := fun α ↦ (hγ α).typeB_compactCurve_eq_standard a θ hs hi hneg α (hφ α)
    d hθd x hx u hu q₀ idG contMDiff_id Function.injective_id hidS f hf hDf
    (fun t ↦ (γ α t).val) (fun _ ↦ rfl) (η α) (fun t ↦ hblock (γ α t))
  obtain ⟨p, p', s, hl, hshort⟩ := exists_typeB_referenceCompactCurves K.subtype a θ hs hi hneg
    φ hφ γ hγ d hθd x hx u hu q₀ idG contMDiff_id Function.injective_id hidS f hf hDf
    (fun α t ↦ (γ α t).val) (fun _ _ ↦ rfl) η (fun α t ↦ hblock (γ α t))
  obtain ⟨basis, hbasis, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x u hu
  obtain ⟨b, idx, hCartan, hSimple⟩ :=
    exists_based_hasCartanType_B_of_rootSetB P (Nat.succ_pos (n + 1)) basis hroots
  obtain ⟨hforward, hreverse⟩ := typeB_compactSpherical_petite_iff_and_individual_of_curves
    P b basis hroots idx hCartan hSimple η hη₀ hcurves p p' s hl hshort
  let wₘ := (typeB_splitWeylEquiv («J» := J)).trans (signedPermutationWeylEquiv_of_rootSetB P basis hroots)
  let Zₘ (α : a.root) := rootCompactGenerator («I» := Iₘ) (η α) (hη₀ α)
  have hDZₘ : (fun α ↦ homLieDifferential («I» := Iₖ) («J» := Iₘ) c.toMonoidHom (Z α)) = Zₘ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom c.toMonoidHom hc (γ α)
      (hγ α).1 (hγ α).2.1).symm
  obtain ⟨q, hq, hclasses, hindividual⟩ :=
    exists_orthogonalSphericalPetite_eq_and_individual_of_comparison
      («I» := Iₖ) (I₀ := Iₘ) P b A K emb f hmem hdir c.toMonoidHom c.surjective
      hcLocal hck hblock (orthogonalProductSplitWeylAction emb)
      typeB_splitWeylAction_mem_ker_iff_cartan wₘ Z
      (fun τ hτ hi hl hn ↦ hforward τ hτ hi (by rw [hDZₘ] at hl; exact hl) hn)
      (fun X _ _ ρ hi hp ↦ by
        let := hi
        rw [hDZₘ]
        exact (hreverse X ρ).mp hp)
  let D : 𝔤 →ₗ⁅ℝ⁆ M := (so' T J ℝ).incl.comp d.toLieHom
  have hQuarter (α : a.root) (H : a) :
      orthogonalProductBlockMatrix (c (γ α (Real.pi / 2))) * (d (H : 𝔤) : M) =
        (d (P.coreflection α H : a) : M) * orthogonalProductBlockMatrix (c (γ α (Real.pi / 2))) := by
    change orthogonalProductBlockMatrix (η α (Real.pi / 2)) * (d (H : 𝔤) : M) =
      (d (P.coreflection α H : a) : M) * orthogonalProductBlockMatrix (η α (Real.pi / 2))
    rw [hηExp]
    exact cartan_root_hom_exp_quarter_intertwines a (mulAutDifferential θ hs hi) hneg
      α (φ α) (hφ α).2.1 (hφ α).2.2.2.1 (hφ α).2.2.2.2.2 D H
  have hnorm (α : a.root) :
      ∃ z : orthogonalProductSplitNormalizer emb, z.val = c (γ α (Real.pi / 2)) ∧
        ∀ H : a, signedCoordinateRepresentation (orthogonalProductSplitWeylAction emb z) (x H) =
          x (P.coreflection α H) :=
    exists_orthogonalSplitNormalizer_of_cartan_intertwines emb x
      (P.coreflection α).toLinearMap (c (γ α (Real.pi / 2))) (fun H ↦ by
        simpa only [hx, LinearEquiv.coe_coe] using hQuarter α H)
  choose z hz hact using hnorm
  let v (α : a.root) : N := ⟨(γ α (Real.pi / 2)).val, (γ α (Real.pi / 2)).property, by
    apply (mem_normalizer_iff_orthogonalProduct_mem_splitNormalizer_of_preimage
      emb A f hmem hdir (γ α (Real.pi / 2)).val (c (γ α (Real.pi / 2)))
      (hblock (γ α (Real.pi / 2)))).mpr
    rw [← hz α]
    exact (z α).property⟩
  refine ⟨b, q.trans wₘ, v, fun _ ↦ rfl, ?_, hclasses, hindividual⟩
  intro α
  rw [MulEquiv.trans_apply, hq (v α) (z α) (hz α).symm]
  change signedPermutationWeylEquiv_of_rootSetB P basis hroots
    (orthogonalProductSplitWeylAction emb (z α)) = RootPairing.weylGroup.ofIdx P α
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  rw [signedPermutationWeylEquiv_of_rootSetB_weight]
  exact signedBasisLinearEquiv_eq_rootReflection_of_coreflection P α basis
    (orthogonalProductSplitWeylAction emb (z α)) x hbasis (hact α) rfl

end Langlands.RealCoveringGroups
