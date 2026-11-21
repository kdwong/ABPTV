import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearConnected
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalGraphCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAProjectedSphericalPetite

/-! # The special linear reference group and its spherical petite types -/

noncomputable section

open Matrix LieAlgebra LieModule LieGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor TypeACompactCayley

attribute [local instance] LieRing.ofAssociativeRing typeADiagonalLieCartan_isCartan
  isTriangularizable_typeADiagonalLieCartan

variable {n : ℕ}

local notation "J" => Fin (n + 2)
local notation "j₀" => (0 : J)
local notation "M" => Matrix J J ℝ
set_option quotPrecheck false in
local notation "E" => ↥(specialLinearCofactorSpace j₀)
local notation "I" => 𝓘(ℝ, E)
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "𝔰𝔩" => LieAlgebra.SpecialLinear.sl J ℝ
local notation "𝔤" => GroupLieAlgebra I SL
local notation "K" => specialLinearOrthogonalSubgroup J
set_option quotPrecheck false in
local notation "Iₖ" => 𝓘(ℝ, ↥(LieAlgebra.Orthogonal.so J ℝ).toSubmodule)
local notation "A" => specialLinearDiagonalCartan J
local notation "θ" => (typeAInverseTranspose («J» := J))

local instance (priority := 2000) typeAReferenceMatrixTopology : TopologicalSpace M :=
  let m : NormedAddCommGroup M := inferInstance
  m.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance typeAReferenceTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)
set_option backward.isDefEq.respectTransparency false in
local instance typeAReferenceComplete : CompleteSpace E := FiniteDimensional.complete ℝ _
local instance typeAReferenceMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _
local instance typeAReferenceCompact : CompactSpace K := compactSpace_typeACompactCayley
local instance typeAReferenceKilling : IsKilling ℝ 𝔰𝔩 := isKilling_typeASpecialLinear
local instance typeAReferenceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The cofactor realization has the actual trace-zero splitting Cartan
and orthogonal compact subgroup. For every normalized root rotation
family it gives both spherical assertions and every quarter-turn class.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_typeAReference_sphericalPetite_with_quarter_turns :
    let f : SL →* Mˣ := Matrix.SpecialLinearGroup.toGL
    let hs := contMDiff_typeAInverseTranspose j₀
    let hi := contMDiff_typeAInverseTranspose_symm j₀
    ∃ (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔩) (hf : ContMDiff I Iₘ ∞ f),
      (∀ X, (d X : M) = matrixGroupLieDifferential f hf X) ∧
      Function.Injective f ∧
      (∀ x, (f (θ x) : M) = (↑((f x)⁻¹) : M)ᵀ) ∧
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      cartanFixedSubgroup θ = K ∧ ContMDiff Iₖ I ∞ (K).subtype ∧
      let a := typeADiagonalLieCartan.comap d.toLieHom
      let : IsKilling ℝ 𝔤 := d.symm.isKilling
      let : a.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv d typeADiagonalLieCartan
      let : IsTriangularizable ℝ a 𝔤 := isTriangularizable_comap_lieEquiv d typeADiagonalLieCartan
      A = Subgroup.centralizer (exponentialSubgroup («M» := I) a.toSubmodule : Set SL) ∧
      ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤),
        (∀ α, IsNormalizedRootHom (IG := I) (IC := Iₖ) a (K).subtype θ hs hi α (φ α)) →
        ∀ (γ : a.root → ℝ → K)
          (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := Iₖ) (K).subtype (φ α) (γ α)),
          let N : Subgroup SL := K ⊓ Subgroup.normalizer (A : Set SL)
          let P := IsKilling.rootSystem a
          let Z := fun α ↦ rootCompactGenerator («I» := Iₖ) (γ α) (hγ α).2.1
          ∃ (b : P.Base) (w : N ⧸ (A).subgroupOf N ≃* P.weylGroup) (v : a.root → N),
            (∀ α, (v α).val = (γ α (Real.pi / 2)).val) ∧
            (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx P α) ∧
            SphericalPetiteClassification («I» := Iₖ) P b A K Z w := by
  classical
  intro f hs hi
  have hf : ContMDiff I Iₘ ∞ f := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact contMDiff_specialLinearCofactor_val j₀
  obtain ⟨d, hD⟩ := exists_specialLinearCofactorLieEquiv_sl j₀
  have hd (X : 𝔤) : (d X : M) = matrixGroupLieDifferential f hf X := by
    rw [matrixGroupLieDifferential_apply, hD]
    exact (mfderiv_specialLinearCofactor_val_one_apply j₀ (show E from X)).symm
  have hfi : Function.Injective f :=
    fun x y h ↦ Subtype.ext (congrArg Units.val h)
  have hfθ (x : SL) : (f (θ x) : M) = (↑((f x)⁻¹) : M)ᵀ := by
    rw [← f.map_inv]
    rfl
  have hθd (X : 𝔤) : (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ :=
    typeACofactorInverseTranspose_mfderiv_matrix j₀ d hD X
  have hfixed : cartanFixedSubgroup θ = K := by
    ext x
    rw [mem_cartanFixedSubgroup, typeAInverseTranspose_fixed_iff]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.property
  have hK : ContMDiff Iₖ I ∞ (K).subtype := contMDiff_typeACompactCayley_subtype j₀
  refine ⟨d, hf, hd, hfi, hfθ, hθd, hfixed, hK, ?_⟩
  intro a _ _ _
  have hdiag (X : 𝔤) : X ∈ a ↔ (d X : M).IsDiag := Iff.rfl
  have hA : A = Subgroup.centralizer (exponentialSubgroup («M» := I) a.toSubmodule : Set SL) := by
    let p := MonoidHom.id SL
    have hp (X : 𝔤) : homLieDifferential («I» := I) («J» := I) p X = X :=
      DFunLike.congr_fun (homLieDifferential_id («I» := I) (G := SL)) X
    have hps : Function.Surjective (homLieDifferential («I» := I) («J» := I) p) :=
      fun X ↦ ⟨X, hp X⟩
    have heq := specialLinearGraph_comap_diagonal_eq_comap_expCentralizer
      p contMDiff_id hps f hf p (fun _ ↦ rfl) d
      (fun X ↦ (hd X).symm.trans (congrArg (fun Y ↦ (d Y : M)) (hp X).symm)) a hdiag
    have ha : (a.toSubmodule : Set 𝔤) = (a : Set 𝔤) := rfl
    simpa only [p, Subgroup.comap_id, exponentialSubgroup, ha, Subgroup.centralizer_closure] using heq
  refine ⟨hA, ?_⟩
  intro φ hφ γ hγ N P Z
  have hExp (α : a.root) (t : ℝ) : (γ α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : M)) := by
    have hg := oneParameter_eq_lieGroupExp (hK.comp (hγ α).1)
      (show (K).subtype (γ α 0) = 1 by rw [(hγ α).2.1, map_one])
      (fun s t ↦ (congrArg (K).subtype ((hγ α).2.2.1 s t)).trans (map_mul (K).subtype _ _)) t
    change (γ α t).val = lieGroupExp («I» := I)
      (t • mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ (K).subtype (γ α s)) 0 (1 : ℝ)) at hg
    rw [(hγ α).2.2.2] at hg
    change (f (γ α t).val : M) = _
    rw [hg, lieGroupExp_naturality f hf, units_val_lieGroupExp]
    apply congrArg NormedSpace.exp
    change matrixGroupLieDifferential f hf (t • normalizedRootGenerator (φ α)) = _
    rw [← hd, map_smul]
    rfl
  obtain ⟨_, w, b, v, hv, hw, hclass⟩ :=
    exists_typeA_sphericalPetite_of_matrix_exponential j₀ (K).subtype d a hdiag θ hs hi
      hθd φ hφ γ (fun α ↦ (hγ α).2.1) hExp
  exact ⟨b, w, v, hv, hw, hclass⟩

end Langlands.RealCoveringGroups
