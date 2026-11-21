import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteRootIndex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteEndpointGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteNormalizedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteDiagonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringNormalizerQuarterGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl

/-! # The matrix root family for the genuine type A classification -/

noncomputable section

open Matrix LieAlgebra LieModule RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

open scoped SpecialLinearCofactor SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E : Type*}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]

local notation "J" => Fin (n + 1)
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "Mat" => Matrix J J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "A" => specialLinearDiagonalCartan J
local notation "M" => A ⊓ K
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "𝔤" j => GroupLieAlgebra (Iₗ j) G
local notation "Sₒ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥Sₒ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "θ" => typeAInverseTranspose («J» := J)

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E)
  (hp : IsCoveringMap (C.proj : E → (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)))

local notation "Co" => typeACompactOrthogonalCover C
local notation "hpo" => typeACompactOrthogonalCover_isCoveringMap C hp
local notation "Kc" => C.preimage K
local notation "Mc" => C.preimage M
local notation "Ac" => C.preimage A
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "N₀" => K ⊓ Subgroup.normalizer (A : Set G)
local notation "πK" => C.proj.comp (C.preimage K).subtype
local notation "γ" => typeACoveredCompactPlaneRotation Co hpo

local instance typeAPetiteFamilyBaseCompact : CompactSpace K := compactSpace_typeACompactCayley
local instance typeAPetiteFamilyBaseRegularity (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
local instance typeAPetiteFamilyTangentFinite (j : J) : FiniteDimensional ℝ (𝔤 j) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(S j))
set_option backward.isDefEq.respectTransparency false in
local instance typeAPetiteFamilyLinearComplete (j : J) : CompleteSpace ↥(S j) :=
  FiniteDimensional.complete ℝ _
local instance typeAPetiteFamilyMatrixComplete : CompleteSpace Mat := FiniteDimensional.complete ℝ _
set_option backward.isDefEq.respectTransparency false in
local instance typeAPetiteFamilyOrthogonalComplete : CompleteSpace ↥Sₒ := FiniteDimensional.complete ℝ _
local instance typeAPetiteFamilyCartan {j : J} (D : (𝔤 j) ≃ₗ⁅ℝ⁆ SpecialLinear.sl J ℝ) :
    (typeADiagonalCartanIn D).IsCartanSubalgebra := typeADiagonalCartanIn_isCartan D
local instance typeAPetiteFamilySplitCartan {j : J} (D : (𝔤 j) ≃ₗ⁅ℝ⁆ SpecialLinear.sl J ℝ) :
    IsTriangularizable ℝ (typeADiagonalCartanIn D) (𝔤 j) := by
  letI : IsKilling ℝ (SpecialLinear.sl J ℝ) := isKilling_typeASpecialLinear
  letI : (typeADiagonalLieCartan («J» := J)).IsCartanSubalgebra := typeADiagonalLieCartan_isCartan
  letI : IsTriangularizable ℝ (typeADiagonalLieCartan («J» := J)) (SpecialLinear.sl J ℝ) :=
    isTriangularizable_typeADiagonalLieCartan
  exact isTriangularizable_comap_lieEquiv D typeADiagonalLieCartan

local notation "ρ" => (Matrix.SpecialLinearGroup.toGL : G →* Matˣ)

/-- The defining special linear matrix inclusion is smooth and faithful
and realizes the ambient Cartan involution. -/
theorem typeA_defining_cartan_involution (j : J)
    (D : (𝔤 j) ≃ₗ⁅ℝ⁆ SpecialLinear.sl J ℝ)
    (hD : ∀ X : 𝔤 j, (D X : Mat) =
      ((show S j from X) : Mat) - ((show S j from X) : Mat).trace • Matrix.single j j 1)
    [IsKilling ℝ (𝔤 j)] :
    ContMDiff (Iₗ j) 𝓘(ℝ, Mat) ∞ ρ ∧ Function.Injective ρ ∧
      IsCartanInvolution (mulAutDifferential θ (contMDiff_typeAInverseTranspose j)
        (contMDiff_typeAInverseTranspose_symm j)) ∧
      ∀ X : typeADiagonalCartanIn D, mulAutDifferential θ (contMDiff_typeAInverseTranspose j)
        (contMDiff_typeAInverseTranspose_symm j) X.val = -X.val := by
  let ξ := mulAutDifferential θ (contMDiff_typeAInverseTranspose j)
    (contMDiff_typeAInverseTranspose_symm j)
  have hξ (X : 𝔤 j) : (D (ξ X) : Mat) = -(D X : Mat)ᵀ :=
    typeACofactorInverseTranspose_mfderiv_matrix j D hD X
  refine ⟨ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    (contMDiff_specialLinearCofactor_val j), fun x y h ↦ Subtype.ext (congrArg Units.val h), ?_, ?_⟩
  · have hinv : Function.Involutive ξ := by
      intro X
      apply D.injective
      apply Subtype.ext
      change (D (ξ (ξ X)) : Mat) = (D X : Mat)
      rw [hξ, hξ, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]
    let r := (SpecialLinear.sl J ℝ).incl.comp D.toLieHom
    have hri : Function.Injective r := Subtype.val_injective.comp D.injective
    have hpos := posDef_derived_cartanForm_of_faithful_matrix ξ r hri hξ
    letI : HasCentralRadical ℝ (𝔤 j) := hasCentralRadical_of_posDef_derived_cartanForm ξ hpos
    exact isCartanInvolution_of_posDef_derived ξ hinv hpos
  · intro X
    apply D.injective
    apply Subtype.ext
    change (D (ξ X.val) : Mat) = (D (-X.val) : Mat)
    have hdiag : (D X.val : Mat).IsDiag := X.property
    rw [hξ, map_neg, show (D X.val : Mat)ᵀ = (D X.val : Mat) by
      rw [← hdiag.diagonal_diag, Matrix.diagonal_transpose]]
    rfl

private theorem root_reflections_generate {ι V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (Q : RootPairing ι ℝ V W) :
    Subgroup.closure (Set.range (weylGroup.ofIdx Q)) = ⊤ := by
  apply top_unique
  rintro ⟨x, hx⟩ hxTop
  clear hxTop
  induction hx using RootPairing.weylGroup.induction with
  | mem i => exact Subgroup.subset_closure ⟨i, rfl⟩
  | one => exact one_mem _
  | mul x y hx hy hx' hy' => exact mul_mem hx' hy'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- For the original covered special linear group there is one family
of normalized rotations indexed by the roots, whose half turns generate
the covered finite Cartan and whose quarter turns generate the covered
normalizer and represent the corresponding Weyl reflections. -/
theorem exists_typeACovered_matrix_root_family (hn : 1 ≤ n) (j : J)
    (D : (𝔤 j) ≃ₗ⁅ℝ⁆ SpecialLinear.sl J ℝ)
    (hD : ∀ X : 𝔤 j, (D X : Mat) =
      ((show S j from X) : Mat) - ((show S j from X) : Mat).trace • Matrix.single j j 1)
    [IsKilling ℝ (𝔤 j)] (hfull : ∀ e : U, γ e (2 * Real.pi) = (Co).z) :
    letI : ChartedSpace ↥Sₒ Kc := typeACoveredCompactChartedSpace Co hpo
    letI : LieGroup Iₒ ∞ Kc := typeACoveredCompactLieGroup Co hpo
    letI : CompactSpace Kc := preimage_compactSpace C K hp
    let a := typeADiagonalCartanIn D
    let Q := IsKilling.rootSystem a
    ∃ (e : a.root → U) (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤 j)
      (m : a.root → Mc) (q : a.root → ↥N) (b : Q.Base) (s : b.support ≃ Fin n)
      (u : Equiv.Perm J ≃* Q.weylGroup),
      (∀ i k, b.cartanMatrix i k = CartanMatrix.A n (s i) (s k)) ∧
      (∀ i : b.support, u (Equiv.swap (s i).castSucc (s i).succ) = weylGroup.ofIdx Q i.val) ∧
      (∀ i k : J, i ≠ k → ∃ α, e α (.inl 0) = i ∧ e α (.inl 1) = k) ∧
      (∀ α, IsNormalizedRootHom (IG := Iₗ j) (IC := Iₒ) a πK θ
        (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α (φ α)) ∧
      (∀ α, IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₒ) πK (φ α) (γ (e α))) ∧
      (∀ α, γ (e α) (2 * Real.pi) = (preimageCover C K).z) ∧
      (∀ α X, mfderiv I₂ (Iₗ j) (typeASpecialLinearPlaneInclusion (e α)) 1 X =
        φ α (sl2TangentLieEquiv X)) ∧
      (∀ α, (m α : E) = (γ (e α) Real.pi : E)) ∧
      (∀ α, (q α : E) = (γ (e α) (Real.pi / 2) : E)) ∧
      Subgroup.closure (Set.range m) = ⊤ ∧ Subgroup.closure (Set.range q) = ⊤ ∧
      ∀ α, (coveredTypeACompactWeylEquiv C).trans u (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α := by
  classical
  letI : ChartedSpace ↥Sₒ Kc := typeACoveredCompactChartedSpace Co hpo
  letI : LieGroup Iₒ ∞ Kc := typeACoveredCompactLieGroup Co hpo
  letI : CompactSpace Kc := preimage_compactSpace C K hp
  letI : ConnectedSpace Kc := connectedSpace_typeA_coveredCompact C hp
  let a := typeADiagonalCartanIn D
  let Q := IsKilling.rootSystem a
  have hcoords := exists_typeA_root_plane_weyl_data (n := n) (V := 𝔤 j) D
  obtain ⟨e, b, s, u, he, hsurj, hCartan, hu, hW⟩ := hcoords
  choose φ hφ hγ hZ hm hdf using fun α : a.root ↦
    exists_typeACovered_normalizedRootHom_on_plane C hp j D hD α (e α) (he α) (hfull (e α))
  let m (α : a.root) : Mc := ⟨(γ (e α) Real.pi : E), hm α⟩
  let c := typeACoveredCartanOrthogonalEquiv C
  have hgen : Subgroup.closure (Set.range m) = ⊤ := by
    have he' : Subgroup.closure (Set.range (c ∘ m)) = ⊤ :=
      typeA_covered_halfRotations_generate Co hpo e hsurj (c ∘ m) (fun _ ↦ rfl)
        (fun α ↦ hfull (e α)) hn
    have hm' := congrArg (Subgroup.map c.symm.toMonoidHom) he'
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _ c.symm.surjective] at hm'
    simpa only [Function.comp_def, MulEquiv.coe_toMonoidHom, c.symm_apply_apply] using hm'
  let v₀ := (typeACompactWeylEquiv (ι := J)).trans u
  choose v hv hvPerm using fun α : a.root ↦ exists_typeACompactNormalizer_quarter (e α)
  have hqproj (α : a.root) : C.proj (γ (e α) (Real.pi / 2) : E) = (v α : G) := by
    rw [hv α, ← typeACompactOrthogonalCover_project_in_ambient C (γ (e α) (Real.pi / 2)),
      typeACoveredCompactPlaneRotation_proj Co hpo (e α) (Real.pi / 2)]
  have hvW (α : a.root) : v₀ (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q α := by
    change u ((typeACompactWeylEquiv (ι := J)) (QuotientGroup.mk (v α))) = weylGroup.ofIdx Q α
    rw [typeACompactWeylEquiv_mk (v α), hvPerm α]
    exact hW α
  have hwgen : Subgroup.closure (Set.range fun α ↦ v₀ (QuotientGroup.mk (v α))) = ⊤ := by
    have hRange : (Set.range fun α ↦ v₀ (QuotientGroup.mk (v α))) =
        Set.range (weylGroup.ofIdx Q) := congrArg Set.range (funext hvW)
    exact (congrArg Subgroup.closure hRange).trans (root_reflections_generate Q)
  let c₀ : Mc ≃* ↥(Kc ⊓ Ac) := MulEquiv.subgroupCongr (by
    change Ac ⊓ Kc = Kc ⊓ Ac
    exact inf_comm _ _)
  have hmc (α : a.root) : (c₀ (m α) : E) = (γ (e α) (Real.pi / 2) : E) ^ 2 := by
    have h := (hγ α).2.2.1 (Real.pi / 2) (Real.pi / 2)
    rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at h
    exact congrArg Subtype.val (h.trans (pow_two _).symm)
  have hgen' : Subgroup.closure (Set.range (c₀ ∘ m)) = ⊤ := by
    calc
      _ = Subgroup.closure (c₀ '' Set.range m) :=
        congrArg Subgroup.closure (Set.range_comp c₀ m)
      _ = (Subgroup.closure (Set.range m)).map c₀.toMonoidHom :=
        (MonoidHom.map_closure c₀.toMonoidHom (Set.range m)).symm
      _ = ⊤ := (congrArg (Subgroup.map c₀.toMonoidHom) hgen).trans
        (Subgroup.map_top_of_surjective c₀.toMonoidHom c₀.surjective)
  have hQuarter := exists_coveringNormalizer_quarter_generators
    («J» := a.root) («G» := G) (E := E) (W := Q.weylGroup)
    C.proj C.surjective A K v v₀ (fun α ↦ (γ (e α) (Real.pi / 2) : E)) hqproj
    (c₀ ∘ m) hmc hgen' hwgen
  obtain ⟨q, _, hq, _, hqgen⟩ := hQuarter
  refine ⟨e, φ, m, q, b, s, u, hCartan, hu, hsurj, hφ, hγ, hZ, hdf,
    fun _ ↦ rfl, hq, hgen, hqgen, fun α ↦ ?_⟩
  change u (coveredTypeACompactWeylEquiv C (QuotientGroup.mk (q α))) = weylGroup.ofIdx Q α
  rw [coveredTypeACompactWeylEquiv_quarter C (e α) (q α) true (by
    simp only [if_true, hq α]
    exact (hqproj α).trans (hv α))]
  exact hW α

end Langlands.RealCoveringGroups
