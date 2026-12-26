import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyPlaneRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalCompactComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalRootGenerators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalOrderedRootBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPrescribedWeylPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteSignedGenerators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalGraphCartan

/-! # The special linear reference group and its spherical petite types -/

noncomputable section

open Matrix LieAlgebra LieModule LieGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

section

open scoped SpecialLinearCofactor TypeACompactCayley SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E H G V B K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace B] {Iₖ : ModelWithCorners ℝ V B}
  [Group K] [TopologicalSpace K] [ChartedSpace B K] [LieGroup Iₖ ∞ K] [CompactSpace K]

local notation "J" => Fin (n + 1)
local notation "M" => Matrix J J ℝ
local notation "𝔤" => GroupLieAlgebra I G
local notation "L" => SpecialLinear.sl J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "Aₘ" => specialLinearDiagonalCartan J
local notation "Kₘ" => specialLinearOrthogonalSubgroup J
local notation "Nₘ" => ((Kₘ ⊓ Subgroup.normalizer (Aₘ : Set SL)) : Subgroup SL)
local notation "𝔰" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
set_option quotPrecheck false in
local notation "Iₘ" => 𝓘(ℝ, ↥𝔰)
local notation "compactEquiv" => (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J))

attribute [local instance] finiteDimensionalGroupLieAlgebra

local instance typeAProjectedCompactSpace : CompactSpace ↥Kₘ := compactSpace_typeACompactCayley

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
/-- The spherical classification on the type A matrix group holds
for the projected normalized generators. Their quarter turns give
the prescribed reflections under the same Weyl identification.

Blueprint: unitary_shimura.type_a_original_cartan
-/
theorem exists_typeA_sphericalPetite_of_matrix_exponential
    (j : J) (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤] [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : M).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hθ hθi X) : M) = -(d X : M)ᵀ)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := Iₖ) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → Kₘ) (hη₀ : ∀ α, η α 0 = 1)
    (hExp : ∀ α t, (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : M))) :
    let P := IsKilling.rootSystem a
    let Z := fun α ↦ rootCompactGenerator (I := Iₘ) (η α) (hη₀ α)
    (∀ α, ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (η α)) ∧
    ∃ (w : Nₘ ⧸ (Aₘ).subgroupOf Nₘ ≃* P.weylGroup) (base : P.Base) (q : a.root → Nₘ),
      (∀ α, (q α).val = (η α (Real.pi / 2)).val) ∧
      (∀ α, w (QuotientGroup.mk (q α)) = RootPairing.weylGroup.ofIdx P α) ∧
      SphericalPetiteClassification (I := Iₘ) P base Aₘ Kₘ Z w := by
  classical
  intro P Z
  obtain ⟨base, s, hbase, hCartan⟩ := exists_typeADiagonalCartanIn_based_typeA d a hdiag
  obtain ⟨u, hu⟩ := exists_weylEquiv_typeA P base s hCartan
  have hpair (α : a.root) : ∃ p q : J, p ≠ q ∧
      (∀ X : a, α.1 X = (d X.val : M) p p - (d X.val : M) q q) ∧
      ∀ i : base.support, (i : a.root) = α →
        p = (s i).castSucc ∧ q = (s i).succ := by
    by_cases h : α ∈ base.support
    · let i : base.support := ⟨α, h⟩
      refine ⟨(s i).castSucc, (s i).succ, ?_, hbase i, fun k hk ↦ ?_⟩
      · intro h
        have hh := congrArg Fin.val h
        simp at hh
      · have hk' : k = i := Subtype.ext hk
        subst k
        exact ⟨rfl, rfl⟩
    · obtain ⟨p, q, _, hpq, hα, _, _⟩ :=
        exists_typeANormalizedRootGenerator_eq_signed_pair b d a hdiag θ hθ hθi hθd α (φ α) (hφ α)
      exact ⟨p, q, hpq, hα, fun i hi ↦ (h (hi ▸ i.property)).elim⟩
  choose p q hpq hcoords hsimple using hpair
  choose e he₀ he₁ using fun α ↦ exists_typeA_planeIndexEquiv (p α) (q α) (hpq α)
  let std (α : a.root) : ℝ → Kₘ := compactEquiv ∘ typeACompactPlaneRotation (e α)
  choose ψ hdf hstd using fun α ↦ exists_typeACompactCayleyPlaneRotation_from_differential j (e α)
  have horient (α : a.root) : η α = std α ∨ η α = (fun t ↦ std α (-t)) := by
    obtain ⟨c, hc, hgen⟩ := typeANormalizedRootGenerator_eq_signed_pair b d a hdiag θ hθ hθi hθd
      α (φ α) (hφ α) (p α) (q α) (hpq α) (hcoords α)
    exact typeACompactCayleyRotation_eq_or_reverse_of_matrixExp j (e α) (η α) c hc (fun t ↦ by
      rw [hExp, hgen, he₀, he₁])
  have hsmooth (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (η α) := by
    rcases horient α with h | h
    · rw [h]
      exact (hstd α).1
    · rw [h]
      exact (hstd α).1.comp contMDiff_id.neg
  let Zstd (α : a.root) := rootCompactGenerator (I := Iₘ) (std α) (hstd α).2.1
  have hZ (α : a.root) : Z α = Zstd α ∨ Z α = -Zstd α := by
    let tangent (f : ℝ → Kₘ) := mfderiv 𝓘(ℝ, ℝ) Iₘ f 0 (1 : ℝ)
    rcases horient α with h | h
    · left
      simpa only [Z, Zstd, tangent, rootCompactGenerator_eq_mfderiv] using congrArg tangent h
    · right
      have hn := rootCompactGenerator_reverse (I := Iₘ) (std α) (hstd α).1 (hstd α).2.1
      rw [rootCompactGenerator_eq_mfderiv, rootCompactGenerator_eq_mfderiv] at hn
      exact (congrArg tangent h).trans hn
  let : ConnectedSpace ↥Kₘ := (pathConnectedSpace_specialLinearOrthogonalSubgroup («J» := J)).connectedSpace
  let : IsTopologicalGroup ↥Kₘ := topologicalGroup_of_lieGroup Iₘ ∞
  let w := (typeACompactWeylEquiv (ι := J)).trans u
  have hclass : SphericalPetiteClassification (I := Iₘ) P base Aₘ Kₘ Zstd w :=
    typeA_sphericalPetiteClassification_for_weylEquiv P base s hCartan
      contMDiff_typeACompactCayley_entry e
      (fun i ↦ (he₀ i).trans (hsimple i i rfl).1)
      (fun i ↦ (he₁ i).trans (hsimple i i rfl).2)
      ψ std hstd (contMDiff_typeACompactCayley_subtype j)
      (fun α ↦ contMDiff_typeASpecialLinearPlaneInclusion_cofactor j (e α)) hdf u hu
  choose v hv hvperm using fun α ↦ exists_typeACompactNormalizer_signedQuarter (e α) (η α) (horient α)
  refine ⟨hsmooth, w, base, v, hv, fun α ↦ ?_,
    (sphericalPetiteClassification_iff_of_signed_generators P base Aₘ Kₘ Zstd Z hZ w).mp hclass⟩
  change u (typeACompactNormalizerPermutation (v α)) = RootPairing.weylGroup.ofIdx P α
  rw [hvperm, he₀, he₁]
  exact typeADiagonalCartanIn_weylEquiv_swap d a hdiag base s hbase u hu α
    (p α) (q α) (hpq α) (hcoords α)

end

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
attribute [local instance] finiteDimensionalGroupLieAlgebra
set_option backward.isDefEq.respectTransparency false in
local instance typeAReferenceComplete : CompleteSpace E := FiniteDimensional.complete ℝ _
local instance typeAReferenceMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _
local instance typeAReferenceCompact : CompactSpace K := compactSpace_typeACompactCayley
local instance typeAReferenceKilling : IsKilling ℝ 𝔰𝔩 := isKilling_typeASpecialLinear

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
    let hi := contMDiff_typeAInverseTranspose j₀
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
