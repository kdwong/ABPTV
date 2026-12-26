import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCentralImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedWeylReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSymplecticLogarithm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixReferenceCompact
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixKilling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalGraphCartan

/-! # Spherical petite types on the symplectic reference group -/

noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

section

open Matrix LieAlgebra LieModule LieGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G V S K V₀ V₁ V₂ D C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace S]
  {J : ModelWithCorners ℝ V S} [Group K] [TopologicalSpace K] [ChartedSpace S K]
  [LieGroup J ∞ K] [CompactSpace K]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [Group D] [TopologicalSpace D] [Group C] [TopologicalSpace C]

local notation "𝔤" => GroupLieAlgebra I G
attribute [local instance] finiteDimensionalGroupLieAlgebra

variable {n : ℕ}
local notation "Idx" => Fin (n + 1)
local notation "Mat" => Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) ℝ
local notation "Sp" => (Matrix.symplecticGroup Idx ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp Idx ℝ
local notation "Kₘ" => symplecticOrthogonalSubgroup Idx
local notation "Aₘ" => symplecticDiagonalMatrixSubgroup Idx

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The prescribed matrix exponential comparison gives both spherical
petite assertions for the other compact image. The same isomorphism of
Weyl quotients transports the prescribed quarter-turn representatives.

Blueprint: unitary_shimura.type_c_spherical_multiplicity_from_table
-/
theorem exists_typeC_sphericalPetite_of_compactComparison
    [ConnectedSpace ↥Kₘ] [IsTopologicalGroup ↥Kₘ]
    [ChartedSpace V₂ ↥Kₘ] [LieGroup 𝓘(ℝ, V₂) ∞ ↥Kₘ] [CompactSpace ↥Kₘ]
    (hEntry : ∀ p q, ContMDiff 𝓘(ℝ, V₂) 𝓘(ℝ, ℝ) ∞ (fun g : Kₘ ↦ g.val.val p q))
    (p : D →* C) (F : D →* Sp) (A : Subgroup C) (K₀ : Subgroup C) (L : Subgroup D)
    (hp : A ≤ p.range) (hF : Aₘ ≤ F.range) (hA : A.comap p = (Aₘ).comap F)
    (hpc : p.ker ≤ Subgroup.center D) (hFc : F.ker ≤ Subgroup.center D)
    (hK₀ : L.map p = K₀) (hKₘ : L.map F = Kₘ)
    [ChartedSpace V₀ L] [LieGroup 𝓘(ℝ, V₀) ∞ L] [CompactSpace L]
    [ChartedSpace V₁ K₀] [LieGroup 𝓘(ℝ, V₁) ∞ K₀] [CompactSpace K₀]
    (p₀ : L →* K₀) (hp₀ : ∀ x : L, (p₀ x).val = p x.val)
    (hd₀ : IsLocalDiffeomorph 𝓘(ℝ, V₀) 𝓘(ℝ, V₁) ∞ p₀)
    (F₀ : L →* Kₘ) (hF₀ : ∀ x : L, (F₀ x).val = F x.val)
    (hdₘ : IsLocalDiffeomorph 𝓘(ℝ, V₀) 𝓘(ℝ, V₂) ∞ F₀)
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤] (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : Mat).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := J) a b θ hθ hθi α (φ α))
    (γ : a.root → ℝ → L) (hγ₀ : ∀ α, γ α 0 = 1)
    (hγ : ∀ α, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V₀) ∞ (γ α))
    (hExp : ∀ α t, (F₀ (γ α t)).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : Mat))) :
    let Q := IsKilling.rootSystem a
    let N₀ := K₀ ⊓ Subgroup.normalizer (A : Set C)
    let β (α : a.root) := p₀ ∘ γ α
    let Z₀ (α : a.root) := rootCompactGenerator (I := 𝓘(ℝ, V₁)) (β α) (by simp [β, hγ₀ α])
    ∃ (w : N₀ ⧸ A.subgroupOf N₀ ≃* Q.weylGroup) (B : Q.Base)
        (v : a.root → N₀),
      (∀ α, (v α).val = (β α (Real.pi / 2)).val) ∧
      (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx Q α) ∧
      SphericalPetiteClassification Q B A K₀ Z₀ w := by
  classical
  intro Q N₀ β Z₀
  let η (α : a.root) := F₀ ∘ γ α
  have hη (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V₂) ∞ (η α) :=
    hdₘ.contMDiff.comp (hγ α)
  obtain ⟨w, B, _, hquarter, heq, hind⟩ :=
    exists_typeC_sphericalPetite_eq_WeylPetite_and_individual_of_matrix_exponential
      hEntry b d a hdiag θ hθ hθi hneg φ hφ η hExp hη
  let Z (α : a.root) := rootCompactGenerator (I := 𝓘(ℝ, V₀)) (γ α) (hγ₀ α)
  let Zₘ (α : a.root) := rootCompactGenerator (I := 𝓘(ℝ, V₂)) (η α)
    (symplecticCompactMatrixExponential_zero (η α) _ (hExp α))
  let Nₘ := Kₘ ⊓ Subgroup.normalizer (Aₘ : Set Sp)
  have hclass : SphericalPetiteClassification Q B Aₘ Kₘ Zₘ w := ⟨heq, hind⟩
  have hDZ₀ : (fun α ↦ homLieDifferential (I := 𝓘(ℝ, V₀)) (J := 𝓘(ℝ, V₁)) p₀ (Z α)) = Z₀ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom p₀ hd₀.contMDiff (γ α) (hγ α) (hγ₀ α)).symm
  have hDZₘ : (fun α ↦ homLieDifferential (I := 𝓘(ℝ, V₀)) (J := 𝓘(ℝ, V₂)) F₀ (Z α)) = Zₘ :=
    funext fun α ↦ (rootCompactGenerator_comp_monoidHom F₀ hdₘ.contMDiff (γ α) (hγ α) (hγ₀ α)).symm
  obtain ⟨q, hq, htransfer⟩ := exists_sphericalPetiteClassification_iff_of_common_central_cover
    Q B p F A Aₘ hp hF hA hpc hFc L K₀ Kₘ hK₀ hKₘ p₀ hp₀ hd₀ F₀ hF₀ hdₘ Z
  have htransfer' := htransfer w
  change SphericalPetiteClassification Q B A K₀ _ (q.trans w) ↔
    SphericalPetiteClassification Q B Aₘ Kₘ _ w at htransfer'
  rw [hDZ₀, hDZₘ] at htransfer'
  choose y hy hw using hquarter
  have hy' (α : a.root) : F (γ α (Real.pi / 2)).val = (y α : Nₘ).val :=
    (hF₀ _).symm.trans (congrArg Subtype.val (hy α).symm)
  have hnₘ : Subgroup.normalizer ((Aₘ).comap F : Set D) =
      (Subgroup.normalizer (Aₘ : Set Sp)).comap F :=
    (Subgroup.comap_normalizer_eq_of_le_range hF).symm
  have hn₀ : Subgroup.normalizer (A.comap p : Set D) =
      (Subgroup.normalizer (A : Set C)).comap p :=
    (Subgroup.comap_normalizer_eq_of_le_range hp).symm
  have hnorm (α : a.root) : (γ α (Real.pi / 2)).val ∈
      Subgroup.normalizer (A.comap p : Set D) := by
    rw [hA, hnₘ, Subgroup.mem_comap, hy' α]
    exact (y α).property.2
  let z (α : a.root) : ↥(L ⊓ Subgroup.normalizer (A.comap p : Set D)) :=
    ⟨(γ α (Real.pi / 2)).val, (γ α (Real.pi / 2)).property, hnorm α⟩
  let v (α : a.root) : N₀ :=
    ⟨(β α (Real.pi / 2)).val, (β α (Real.pi / 2)).property, by
      change (p₀ (γ α (Real.pi / 2))).val ∈ Subgroup.normalizer (A : Set C)
      rw [hp₀]
      change (γ α (Real.pi / 2)).val ∈ (Subgroup.normalizer (A : Set C)).comap p
      rw [← hn₀]
      exact hnorm α⟩
  refine ⟨q.trans w, B, v, fun _ ↦ rfl, fun α ↦ ?_, htransfer'.mpr hclass⟩
  rw [MulEquiv.trans_apply, hq (z α) (v α) (y α) (hp₀ _).symm (hy' α)]
  exact hw α

end

section

open LieGroups Matrix Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "Form" => Matrix.J ι ℝ
set_option quotPrecheck false in
local notation "Kₘ" => ↥(symplecticOrthogonalSubgroup ι)

attribute [local instance] LieRing.ofAssociativeRing
local instance (priority := 2000) symplecticReferenceMatrixTopology : TopologicalSpace Mat :=
  let n : NormedAddCommGroup Mat := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance symplecticReferenceMatrixComplete : CompleteSpace Mat :=
  FiniteDimensional.complete ℝ _

private def symplecticCompactUnits : Kₘ →* Matˣ where
  toFun g := ⟨g.val.val, g.val.val.transpose,
    (Matrix.mem_orthogonalGroup_iff (A := g.val.val)).mp g.property,
    (Matrix.mem_orthogonalGroup_iff' (A := g.val.val)).mp g.property⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

private theorem compactSpace_symplecticReferenceMatrix : CompactSpace Kₘ := by
  let f : Kₘ → Mat := fun x ↦ x.val.val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  apply isCompact_univ_iff.mp
  apply hf.isCompact_iff.mpr
  have hRange : Set.range f =
      (Matrix.orthogonalGroup (ι ⊕ ι) ℝ : Set Mat) ∩ {A | Aᵀ * Form * A = Form} := by
    ext A
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.property, SymplecticGroup.mem_iff'.mp x.val.property⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨⟨A, SymplecticGroup.mem_iff'.mpr h₂⟩, h₁⟩, rfl⟩
  rw [Set.image_univ, hRange]
  exact (isCompact_orthogonalGroup_matrix (ι ⊕ ι)).inter_right
    (isClosed_eq ((continuous_id.matrix_transpose.mul continuous_const).mul continuous_id)
      continuous_const)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The connected symplectic reference group has its prescribed
Cartan involution and the actual standard compact matrix subgroup.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_symplecticReferenceIntegration (r : ℕ) :
    let ι := Fin r
    let M := Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
    let 𝔰 := LieAlgebra.Symplectic.sp ι ℝ
    let s := 𝔰.comap (unitsLieAlgebraEquiv (A := M)).toLieHom
    ∃ C : LieSubalgebraIntegration s,
      let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
      let R := C.presentation.toMonoidHom
      ∃ (d : GroupLieAlgebra I C.Carrier ≃ₗ⁅ℝ⁆ 𝔰) (θ : MulAut C.Carrier)
        (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm),
        (∀ X, (d X : M) = matrixGroupLieDifferential R C.presentation.contMDiff X) ∧
        (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
        Function.Involutive θ ∧
        (∀ x, (R (θ x) : M) = (↑((R x)⁻¹) : M)ᵀ) ∧
        (∀ x, (R x : M) ∈ Matrix.symplecticGroup ι ℝ) ∧
        let L := cartanFixedSubgroup θ
        CompactSpace L ∧ ConnectedSpace L ∧
          ∃ (n : ℕ) (c₀ : ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup ι)),
            letI := c₀
            ∃ k₀ : LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup ι),
              letI := k₀
              ∃ (c : ChartedSpace (Fin n → ℝ) L) (e : ↥(symplecticOrthogonalSubgroup ι) ≃* L),
                letI := c
                LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ L ∧
                ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ e ∧
                ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ e.symm ∧
                ContMDiff 𝓘(ℝ, Fin n → ℝ) I ∞ L.subtype ∧
                ∀ x, (R (e x).val : M) = x.val.val := by
  intro ι M 𝔰 s
  obtain ⟨C, d, θ, hd, hs, hinv, hθ, hθd⟩ :=
    exists_matrixReferenceIntegration 𝔰 symplecticNegativeTranspose (fun _ ↦ rfl)
  let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
  let R := C.presentation.toMonoidHom
  let B := Matrix.J ι ℝ
  let L := cartanFixedSubgroup θ
  let : CompleteSpace (lieSubalgebraModelSubmodule s) := FiniteDimensional.complete ℝ _
  have hR : ContMDiff I 𝓘(ℝ, M) ∞ R := C.presentation.contMDiff
  have hRi := C.presentation.injective
  have he : θ.symm = θ := by
    ext x
    exact θ.injective ((θ.apply_symm_apply x).trans (hinv x).symm)
  have hi : ContMDiff I I ∞ θ.symm := he.symm ▸ hs
  have hD (X : GroupLieAlgebra I C.Carrier) :
      (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ :=
    congrArg Subtype.val (hθd X)
  have hform (x : C.Carrier) : (R x : M) ∈ Matrix.symplecticGroup ι ℝ := by
    apply SymplecticGroup.mem_iff'.mpr
    exact (matrixGroupHom_preserves_form_and_det_of_skewAdjoint R hR B
      (Matrix.isUnit_det_J ι ℝ).ne_zero (fun X ↦ (hd X) ▸ (d X).property) x).1
  obtain ⟨n, c₀, k₀⟩ := exists_symplecticOrthogonalSubgroup_lieStructure r
  let K := ↥(symplecticOrthogonalSubgroup ι)
  let J := 𝓘(ℝ, Fin n → ℝ)
  letI : ChartedSpace (Fin n → ℝ) K := c₀
  letI : LieGroup J ∞ K := k₀
  letI : PathConnectedSpace K := pathConnectedSpace_symplecticOrthogonalSubgroup
  letI : CompactSpace K := compactSpace_symplecticReferenceMatrix
  let Q : K →* Mˣ := symplecticCompactUnits
  have hQi : Function.Injective Q := fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg Units.val h))
  have hQ : ContMDiff J 𝓘(ℝ, M) ∞ Q := by
    apply TauCeti.Lie.contMDiff_of_continuous_monoidHom
    have hval : Continuous (fun g : K ↦ (g.val.val : M)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact Units.continuous_iff.mpr ⟨hval, hval.matrix_transpose⟩
  have hLie (v : GroupLieAlgebra J K) : matrixGroupLieDifferential Q hQ v ∈ 𝔰 :=
    matrixGroupLieDifferential_mem_skewAdjoint Q hQ B
      (fun x ↦ SymplecticGroup.mem_iff'.mp x.val.property) v
  obtain ⟨q, _, hq, _⟩ := exists_referenceMatrixHom 𝔰 R hR hRi d hd Q hQ hLie
  have hqR (x : K) : R (q x) = Q x := DFunLike.congr_fun hq x
  have hN : L.map R = Q.range := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hθx : θ x = x := hx
      have hx' := hθ x
      rw [hθx] at hx'
      have horth : (R x : M) ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ := by
        apply (Matrix.mem_orthogonalGroup_iff' (ι ⊕ ι) ℝ).mpr
        have ht := congrArg Matrix.transpose hx'
        rw [transpose_transpose] at ht
        rw [ht, Units.inv_mul]
      exact ⟨⟨⟨(R x : M), hform x⟩, horth⟩, Units.ext rfl⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨q x, ?_, hqR x⟩
      change θ (q x) = q x
      apply hRi
      apply Units.ext
      rw [hθ, hqR]
      exact Matrix.transpose_transpose _
  obtain ⟨hc, hconn, c, e, hLg, hS, hSi, hInc, heq⟩ :=
    exists_referenceCompact_lieStructure 𝔰 R hR hRi d hd L Q hQ hQi hN hLie
  exact ⟨C, d, θ, hs, hi, hd, hD, hinv, hθ, hform, hc, hconn,
    n, c₀, k₀, c, e, hLg, hS, hSi, hInc, fun x ↦ congrArg Units.val (heq x)⟩

end

open LieAlgebra LieModule LieGroups Matrix

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_symplecticDiagonalCartan isTriangularizable_symplecticDiagonalCartan

variable {E V W G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {n : ℕ}

local notation "I" => 𝓘(ℝ, E)
local notation "Iₖ" => 𝓘(ℝ, V)
local notation "𝔤" => GroupLieAlgebra I G
local notation "J" => Fin (n + 1)
local notation "M" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ
local notation "Aₘ" => symplecticDiagonalMatrixSubgroup J
local notation "Kₘ" => symplecticOrthogonalSubgroup J
local notation "I₀" => 𝓘(ℝ, W)

local instance (priority := 2000) typeCReferenceMatrixTopology : TopologicalSpace M :=
  let m : NormedAddCommGroup M := inferInstance
  m.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance typeCReferenceMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _
attribute [local instance] finiteDimensionalGroupLieAlgebra
local instance typeCReferenceKilling : IsKilling ℝ 𝔰𝔭 := isKilling_sp

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7800000 in
/-- The symplectic reference realization with its actual diagonal and
compact subgroups has both spherical assertions for the prescribed
family and realizes every prescribed quarter-turn class.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_typeCReference_sphericalPetite_with_quarter_turns
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f) (hfi : Function.Injective f)
    (hSp : ∀ g, (f g : M) ∈ Matrix.symplecticGroup J ℝ)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hd : ∀ X, (d X : M) = matrixGroupLieDifferential f hf X)
    (θ : MulAut G) (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ)
    [ChartedSpace V (cartanFixedSubgroup θ)] [LieGroup Iₖ ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)] [ConnectedSpace (cartanFixedSubgroup θ)]
    (hK : ContMDiff Iₖ I ∞ (cartanFixedSubgroup θ).subtype)
    [ChartedSpace W Kₘ] [LieGroup I₀ ∞ Kₘ]
    (c : ↥(cartanFixedSubgroup θ) ≃* Kₘ)
    (hc : ContMDiff Iₖ I₀ ∞ c) (hci : ContMDiff I₀ Iₖ ∞ c.symm)
    (hcval : ∀ k, (f k.val : M) = (c k).val.val) :
    let a := symplecticDiagonalCartan.comap d.toLieHom
    let : IsKilling ℝ 𝔤 := d.symm.isKilling
    let : a.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv d symplecticDiagonalCartan
    let : IsTriangularizable ℝ a 𝔤 := isTriangularizable_comap_lieEquiv d symplecticDiagonalCartan
    let K := cartanFixedSubgroup θ
    let A := Subgroup.centralizer (exponentialSubgroup («M» := I) a.toSubmodule : Set G)
    Finite ↥(A ⊓ K) ∧
    (∀ H : a, mulAutDifferential θ hs hi (H : 𝔤) = -(H : 𝔤)) ∧
    ∀ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤),
      (∀ α, IsNormalizedRootHom (IG := I) (IC := Iₖ) a K.subtype θ hs hi α (φ α)) →
      ∀ (γ : a.root → ℝ → K)
        (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := Iₖ) K.subtype (φ α) (γ α)),
        let N := K ⊓ Subgroup.normalizer (A : Set G)
        let P := IsKilling.rootSystem a
        let Z := fun α ↦ rootCompactGenerator («I» := Iₖ) (γ α) (hγ α).2.1
        ∃ (b : P.Base) (w : N ⧸ A.subgroupOf N ≃* P.weylGroup) (v : a.root → N),
          (∀ α, (v α).val = (γ α (Real.pi / 2)).val) ∧
          (∀ α, w (QuotientGroup.mk (v α)) = RootPairing.weylGroup.ofIdx P α) ∧
          SphericalPetiteClassification P b A K Z w := by
  classical
  intro a _ _ _ K A
  letI : CompactSpace Kₘ := c.surjective.compactSpace hc.continuous
  letI : ConnectedSpace Kₘ := c.surjective.connectedSpace hc.continuous
  letI : IsTopologicalGroup ↥Kₘ := topologicalGroup_of_lieGroup I₀ ∞
  let F : G →* Sp :=
    { toFun := fun x ↦ ⟨(f x : M), hSp x⟩
      map_one' := Subtype.ext (congrArg Units.val f.map_one)
      map_mul' := fun x y ↦ Subtype.ext (congrArg Units.val (f.map_mul x y)) }
  have hFi : Function.Injective F := fun x y h ↦ hfi (Units.ext (congrArg Subtype.val h))
  have hCompact (k : K) : F k.val = (c k).val := Subtype.ext (hcval k)
  have hdiag (X : 𝔤) : X ∈ a ↔ (d X : M).IsDiag := Iff.rfl
  have hneg (H : a) : mulAutDifferential θ hs hi (H : 𝔤) = -(H : 𝔤) := by
    apply d.injective
    apply Subtype.ext
    have hT : (d (H : 𝔤) : M)ᵀ = (d (H : 𝔤) : M) := by
      rw [← ((hdiag H.val).mp H.property).diagonal_diag, Matrix.diagonal_transpose]
    change (d (mulAutDifferential θ hs hi (H : 𝔤)) : M) = (d (-(H : 𝔤)) : M)
    rw [hθd, hT, map_neg] <;> rfl
  let p := MonoidHom.id G
  have hp (X : 𝔤) : homLieDifferential («I» := I) («J» := I) p X = X :=
    DFunLike.congr_fun (homLieDifferential_id («I» := I) (G := G)) X
  have hps : Function.Surjective (homLieDifferential («I» := I) («J» := I) p) :=
    fun X ↦ ⟨X, hp X⟩
  have hA : A.comap p = (Aₘ).comap F := by
    have heq := symplecticGraph_comap_diagonal_eq_comap_expCentralizer
      p contMDiff_id hps f hf F (fun _ ↦ rfl) d
      (fun X ↦ (hd X).symm.trans (congrArg (fun Y ↦ (d Y : M)) (hp X).symm)) a hdiag
    have ha : (a.toSubmodule : Set 𝔤) = (a : Set 𝔤) := rfl
    simpa only [A, exponentialSubgroup, ha, Subgroup.centralizer_closure] using heq.symm
  have hExp (X : 𝔤) : (f (lieGroupExp («I» := I) X) : M) = NormedSpace.exp (d X : M) := by
    rw [lieGroupExp_naturality f hf, units_val_lieGroupExp]
    exact congrArg (fun Y : M ↦ NormedSpace.exp Y) (hd X).symm
  have hF : Aₘ ≤ F.range := by
    intro x hx
    obtain ⟨k, H, _, _, h⟩ := exists_compactSymplectic_mul_exp_of_mem_diagonal x hx
    refine ⟨(c.symm k).val * lieGroupExp («I» := I) (d.symm H), ?_⟩
    apply Subtype.ext
    rw [F.map_mul]
    change (F (c.symm k).val : M) * (f (lieGroupExp («I» := I) (d.symm H)) : M) = (x : M)
    rw [hCompact, c.apply_symm_apply, hExp, d.apply_symm_apply]
    exact h.symm
  have hKₘ : K.map F = Kₘ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [show F y = (c ⟨y, hy⟩).val from hCompact ⟨y, hy⟩]
      exact (c ⟨y, hy⟩).property
    · intro hx
      let k : Kₘ := ⟨x, hx⟩
      exact ⟨(c.symm k).val, (c.symm k).property,
        (hCompact (c.symm k)).trans (congrArg Subtype.val (c.apply_symm_apply k))⟩
  letI : Finite ↥(Aₘ ⊓ Kₘ) := finite_typeCCompactCartanIntersection
  have hfinite : Finite ↥(A ⊓ K) := by
    have hAc : A = (Aₘ).comap F := by simpa only [p, Subgroup.comap_id] using hA
    let j (x : ↥(A ⊓ K)) : ↥(Aₘ ⊓ Kₘ) := by
      refine ⟨F x.val, ?_, ?_⟩
      · change x.val ∈ (Aₘ).comap F
        rw [← hAc]
        exact x.property.1
      · rw [← hKₘ]
        exact ⟨x.val, x.property.2, rfl⟩
    exact Finite.of_injective j (fun x y h ↦ Subtype.ext (hFi (congrArg Subtype.val h)))
  refine ⟨hfinite, hneg, ?_⟩
  intro φ hφ γ hγ N P Z
  let c₀ : K ≃ₘ⟮Iₖ, I₀⟯ ↥Kₘ :=
    { toEquiv := c.toEquiv, contMDiff_toFun := hc, contMDiff_invFun := hci }
  let p₀ := MonoidHom.id ↥K
  have hp₀ : IsLocalDiffeomorph Iₖ Iₖ ∞ p₀ := (Diffeomorph.refl Iₖ ↥K ∞).isLocalDiffeomorph
  have hpker : p.ker ≤ Subgroup.center G := by
    rw [p.ker_eq_bot_iff.mpr Function.injective_id]
    exact bot_le
  have hFker : F.ker ≤ Subgroup.center G := by
    rw [F.ker_eq_bot_iff.mpr hFi]
    exact bot_le
  have hγExp (α : a.root) (t : ℝ) : (c (γ α t)).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : M)) := by
    have h := oneParameter_eq_lieGroupExp (hK.comp (hγ α).1)
      (show K.subtype (γ α 0) = 1 by rw [(hγ α).2.1, map_one])
      (fun s t ↦ (congrArg K.subtype ((hγ α).2.2.1 s t)).trans (map_mul K.subtype _ _)) t
    change (γ α t).val = lieGroupExp («I» := I)
      (t • mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ K.subtype (γ α s)) 0 (1 : ℝ)) at h
    rw [(hγ α).2.2.2] at h
    rw [← hcval, h, hExp]
    simp only [map_smul] <;> rfl
  obtain ⟨w, b, v, hv, hw, hclass⟩ := exists_typeC_sphericalPetite_of_compactComparison
    (n := n) («I» := I) («J» := Iₖ) contMDiff_symplecticOrthogonalSubgroup_entry p F A K K
    (fun x _ ↦ ⟨x, rfl⟩) hF hA hpker hFker (Subgroup.map_id K) hKₘ
    p₀ (fun _ ↦ rfl) hp₀ c.toMonoidHom (fun k ↦ (hCompact k).symm) c₀.isLocalDiffeomorph
    K.subtype d a hdiag θ hs hi hneg φ hφ γ (fun α ↦ (hγ α).2.1) (fun α ↦ (hγ α).1) hγExp
  exact ⟨b, w, v, hv, hw, hclass⟩

end Langlands.RealCoveringGroups
