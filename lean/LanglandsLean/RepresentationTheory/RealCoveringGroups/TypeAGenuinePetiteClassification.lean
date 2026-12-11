import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCoverComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactSingleFactorRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorHom
import Mathlib.Data.Setoid.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalCompactPetiteFamilies

/-! # Genuine petite compact types for the double cover of the real special linear group

This is Lemma 12.2 of Adams, Barbasch, Paul, Trapa and Vogan.
-/

noncomputable section

open CategoryTheory LieAlgebra LieModule Matrix RootPairing Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false

attribute [local instance] canonicalComplexRealModule canonicalComplexScalarTower

set_option quotPrecheck false

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E : Type*}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "A" => specialLinearDiagonalCartan J
local notation "M" => A ⊓ K
local notation "Sₒ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥Sₒ)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E)
  (hp : IsCoveringMap (C.proj : E → (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)))

local notation "Co" => typeACompactOrthogonalCover C
local notation "hpo" => (preimage_proj_isCoveringMap C K hp).homeomorph_comp
  (specialOrthogonalHomeomorphSpecialLinearOrthogonalSubgroup («J» := J)).symm
local notation "Kc" => C.preimage K
local notation "Mc" => C.preimage M
local notation "Cc" => preimageCover C M
local notation "Ac" => C.preimage A
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "D" => Subgroup.subgroupOf Ac N
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ Kc)
local notation "iM" => Subgroup.inclusion (show Mc ≤ Kc from fun _ h ↦ h.2)
local notation "γ" => typeACoveredCompactPlaneRotation Co hpo
local notation "w" => coveredTypeACompactWeylEquiv C

private local instance : CompactSpace K := compactSpace_typeACompactCayley
private local instance : Finite (↥M) := finite_typeACompactCartanIntersection
private local instance : Finite Mc := finite_preimage_of_finite C M
private local instance : Finite ↥(Ac ⊓ Kc) := by
  simpa only [RealCoveringGroup.AlgebraicDoubleCover.preimage, Subgroup.comap_inf] using
    (finite_preimage_of_finite C M)

local notation "Z" => fun e ↦ rootCompactGenerator (I := Iₒ) (γ e)
  (typeACoveredCompactPlaneRotation_zero Co hpo e)

/-- The irreducible genuine compact types petite for the given normalized
matrix rotation family. The spectral bound is the bound in Definition 4.9
of ABPTV for a simply laced root system. -/
def TypeAGenuinePetiteCompactObjects {ι : Type*} (e : ι → U) :
    ObjectProperty (FDRep ℂ Kc) :=
  letI : ChartedSpace ↥Sₒ Kc := typeACoveredCompactChartedSpace Co hpo
  fun μ ↦
  (preimageCover C K).IsGenuine μ.ρ ∧ Representation.IsIrreducible μ.ρ ∧
    ∃ hs : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ.ρ,
      HasRepresentationLevelAtMost _ μ.ρ hs (Z ∘ e) 2

/-- The compact representation of the prescribed spin label and degree,
with its highest weight, inducing type, and Weyl multiplicity. -/
def TypeAGenuinePetiteDegreeWitness {ι : Type} (e : ι → U) [ChartedSpace ↥Sₒ Kc] [LieGroup Iₒ ∞ Kc]
    (p : Fin r ↪ J) (opp : J → J) (ho : Function.Involutive opp) (h : J → ℝ)
    (d : (ℂ ⊗[ℝ] GroupLieAlgebra Iₒ Kc) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (F : Quotient (isIsomorphicSetoid (TypeAGenuinePetiteCompactObjects C hp e).FullSubcategory) ≃
      TypeASpinLabel n × Fin (r + 1))
    (δ : FDRep ℂ Mc) (b : TypeASpinLabel n) (k : Fin (r + 1)) : Prop :=
  ∃ (μ : (TypeAGenuinePetiteCompactObjects C hp e).FullSubcategory)
    (hs : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ.obj.ρ)
    (μ₀ : Representation ℂ Kc δ)
    (hs₀ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ₀)
    (hδ : μ₀.comp iM = δ.ρ),
    F (Quotient.mk _ μ) = (b, k) ∧
    HasRepresentationLevelAtMost _ μ₀ hs₀ (Z ∘ e) (1 / 2) ∧
    HasPairedCompactHighestWeight p opp ho h d inferInstance μ₀ hs₀
      (fun i ↦ (typeAGenuinePetiteDoubledWeight r 0 (typeAPetiteLastNegative b 0) i : ℂ) / 2) ∧
    HasPairedCompactHighestWeight p opp ho h d inferInstance μ.obj.ρ hs
      (fun i ↦ (typeAGenuinePetiteDoubledWeight r k.val (typeAPetiteLastNegative b k.val) i : ℂ) / 2) ∧
    (k.val = 0 → Nonempty (Representation.Equiv μ₀ μ.obj.ρ)) ∧
    IsIsotypicOfType ℂ[Mc] (Representation.asModule (μ.obj.ρ.comp iM))
      (Representation.asModule δ.ρ) ∧
    Nonempty ((compactMultiplicityRepresentation («A» := Ac) («K» := Kc) (μ := μ.obj.ρ) hδ).Equiv
      ((typeATwoRowFDRep n k.val).ρ.comp (w).toMonoidHom)) ∧
    Nonempty (Representation.Equiv
      (normalizerTensorRepresentation D (μ₀.comp iN) ((typeATwoRowFDRep n k.val).ρ.comp (w).toMonoidHom))
      (μ.obj.ρ.comp iN))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 60000 in
/-- Lemma 12.2 of ABPTV for an arbitrary connected double cover of the
real matrix special linear group of degree at least two. The compact
classes are parametrized by the inducing spin label and the second row
length of the Weyl representation. In paired compact Cartan coordinates
their highest weights have first `k` entries of magnitude $3/2$ and
remaining entries of magnitude $1/2$, with the last sign specified by
`typeAPetiteLastNegative`. At degree zero the compact representation
itself restricts irreducibly to the original genuine inducing type.
For every degree the multiplicity is the two-row Specht representation
for the actual Weyl action of Definition 10.5.

Blueprint: unitary_shimura.type_a_genuine_petite_compact_types
-/
theorem exists_typeA_genuine_petite_compact_classification (hn : 1 ≤ n) :
    letI : ChartedSpace ↥Sₒ Kc := typeACoveredCompactChartedSpace Co hpo
    letI : LieGroup Iₒ ∞ Kc := typeACoveredCompactLieGroup Co hpo
    ∃ (ι : Type) (e : ι → U) (opp : J → J) (ho : Function.Involutive opp)
      (p : Fin r ↪ J) (h : J → ℝ)
      (d : (ℂ ⊗[ℝ] GroupLieAlgebra Iₒ Kc) ≃ₗ⁅ℂ⁆
        skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (label : GenuineFiniteCartanClasses Cc ≃ TypeASpinLabel n)
      (F : Quotient (isIsomorphicSetoid (TypeAGenuinePetiteCompactObjects C hp e).FullSubcategory) ≃
        TypeASpinLabel n × Fin (r + 1))
      (a₀ : Fin r → ι) (c : Even (n + 1) → Mc),
      (∀ i j : J, i ≠ j → ∃ a, e a (.inl 0) = i ∧ e a (.inl 1) = j) ∧
      (∀ i, h (opp i) = -h i) ∧ Function.Injective h ∧
      (∀ i, 0 < h (p i)) ∧ (∀ i, 0 < h i → ∃ j, p j = i) ∧ StrictAnti (h ∘ p) ∧
      ((∃ i, opp i = i) → Odd (n + 1)) ∧
      (∀ i : Fin r, e (a₀ i) (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false) ∧
        e (a₀ i) (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true) ∧
        d (Complex.I ⊗ₜ[ℝ] Z (e (a₀ i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      (∀ H, iM (c H) = ((Finset.univ : Finset (Fin r)).toList.map
        (fun i ↦ γ (e (a₀ i)) Real.pi)).prod) ∧
      (∀ (δ : FDRep ℂ Mc) (hi : Representation.IsIrreducible δ.ρ)
        (hg : (Cc).IsGenuine δ.ρ) (H : Even (n + 1)) (v : δ),
        δ.ρ (c H) v = ((-Complex.I) ^ r *
          (if (label (Quotient.mk _ ⟨δ, hi, hg⟩)).val then -1 else 1)) • v) ∧
      ∀ (δ : FDRep ℂ Mc) (hi : Representation.IsIrreducible δ.ρ)
        (hg : (Cc).IsGenuine δ.ρ) (k : Fin (r + 1)),
        let b := label (Quotient.mk _ ⟨δ, hi, hg⟩)
        TypeAGenuinePetiteDegreeWitness C hp e p opp ho h d F δ b k := by
  classical
  letI : ChartedSpace ↥Sₒ Kc := typeACoveredCompactChartedSpace Co hpo
  letI : LieGroup Iₒ ∞ Kc := typeACoveredCompactLieGroup Co hpo
  letI : CompactSpace Kc := preimage_compactSpace C K hp
  letI : ConnectedSpace Kc := connectedSpace_typeA_coveredCompact C hp
  have hfull := typeACoveredCompactPlaneRotation_two_pi_eq_z Co hpo
  let P := TypeAGenuinePetiteCompactObjects C hp (id : U → U)
  have hP (μ : FDRep ℂ Kc) : P μ ↔ IsTypeBRightCompactPetite Co hpo μ.ρ := by
    constructor
    · rintro ⟨hg, hi, hs, hl⟩
      refine ⟨hg, hi, hs, by norm_num, fun e ↦ ?_⟩
      exact genuine_rotation_spectral_bound_three_halves inferInstance μ.ρ hs (γ e)
        (contMDiff_typeACoveredCompactPlaneRotation Co hpo e)
        (typeACoveredCompactPlaneRotation_zero Co hpo e)
        (typeACoveredCompactPlaneRotation_add Co hpo e)
        (typeACoveredCompactPlaneRotation_four_pi Co hpo e)
        (by rw [hfull]; exact LinearMap.ext hg) (hl.2 e)
    · rintro ⟨hg, hi, hs, hl⟩
      exact ⟨hg, hi, hs, hl.mono (by norm_num)⟩
  let a := typeACoveredCartanOrthogonalEquiv C
  let Γ := (Co).preimage (diagonalSignsToSpecialOrthogonal (ι := J)).range
  let CΓ := preimageCover Co (diagonalSignsToSpecialOrthogonal (ι := J)).range
  let Nₒ := typeBRightCompactNormalizer Co
  let Dₒ := (typeBRightCompactNormalizerPermutation Co).ker
  let wₒ := typeBRightCompactWeylEquiv Co
  let jₒ := (Γ).subtype.comp a.toMonoidHom
  have hjₒ : jₒ = iM := by
    apply MonoidHom.ext
    intro m
    apply Subtype.ext
    rfl
  let 𝒞 : ObjectProperty (FDRep ℂ Mc) := fun δ ↦ IsIrreducible δ.ρ ∧ (Cc).IsGenuine δ.ρ
  let Q := QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
  letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ _
  letI : IsModuleTopology ℝ (CliffordAlgebra Q) := ⟨rfl⟩
  obtain ⟨Eₛ, hz, hx⟩ := exists_specialOrthogonal_cover_spin_equiv Co hpo hn
  letI : Finite Γ := finite_typeBRightCompactCartan Co
  letI : Finite Nₒ := finite_typeBRightCompactNormalizer Co
  letI : Finite Dₒ := inferInstance
  let dₒ := (typeBRightCompactNormalizerCartanEquiv Co).trans a.symm
  let T₀ (μ : P.FullSubcategory) (δ : 𝒞.FullSubcategory) (k : Fin (r + 1)) : Prop :=
    ∃ μ₀ : Representation ℂ Kc δ.obj, μ₀.comp jₒ = δ.obj.ρ ∧ (Co).IsGenuine μ₀ ∧
      HasTypeBRightCompactPlaneLevel Co hpo μ₀ (1 / 2) ∧
      HasTypeBRightCompactTwoRowRestriction Co μ₀ k.val μ.obj.ρ
  have hA (μ : P.FullSubcategory) : ∃ δ k, T₀ μ δ k := by
    have hμ := (hP μ.obj).mp μ.property
    letI : IsIrreducible μ.obj.ρ := hμ.2.1
    letI : Nontrivial μ.obj := IsSimpleModule.nontrivial ℂ[Kc] (Representation.asModule μ.obj.ρ)
    let τ := μ.obj.ρ.comp (Γ).subtype
    obtain ⟨v, hv⟩ := exists_ne (0 : μ.obj)
    obtain ⟨δ, hi, u, f, hfu, hfv⟩ := exists_irreducible_fdRep_split_intertwiner τ v hv
    have hu : Function.Injective u := (show Function.LeftInverse f u from hfu).injective
    letI : IsIrreducible δ.ρ := hi
    have hg : (CΓ).IsGenuine δ.ρ := by
      intro v; apply hu; rw [map_neg]
      exact (u.isIntertwining δ.ρ τ (CΓ).z v).trans (hμ.1 (u v))
    have hf : f ≠ 0 := fun h ↦ hfv (DFunLike.congr_fun h v)
    obtain ⟨μ₀, hres, hg₀, _, hhalf, k, hk, ht⟩ :=
      exists_typeBRightCompactTwoRow_of_cartan_quotient Co hpo Eₛ hz hx hn μ.obj.ρ hμ δ.ρ hg f hf
    let δ' := FDRep.of (δ.ρ.comp a.toMonoidHom)
    have hi' : IsIrreducible δ'.ρ :=
      (irreducible_comp_surjective_iff _ a.surjective _).mpr hi
    have hg' : (Cc).IsGenuine δ'.ρ := hg
    have hres' : μ₀.comp jₒ = δ'.ρ := by
      simpa only [δ', FDRep.of_ρ', jₒ, MonoidHom.comp_assoc] using
        congrArg (fun ρ ↦ ρ.comp a.toMonoidHom) hres
    exact ⟨⟨δ', hi', hg'⟩, ⟨k, by omega⟩, μ₀, hres', hg₀, hhalf, ht⟩
  let inducing (δ : 𝒞.FullSubcategory) := δ.obj.ρ.comp a.symm.toMonoidHom
  let families := fun δ : 𝒞.FullSubcategory ↦
    letI : IsIrreducible (inducing δ) :=
      (irreducible_comp_surjective_iff _ a.symm.surjective _).mpr δ.property.1
    exists_typeBRightCompactTwoRow_family Co hpo Eₛ hz hx hn (inducing δ) δ.property.2
  have hBD (δ : 𝒞.FullSubcategory) (k : Fin (r + 1)) : ∃ μ, T₀ μ δ k := by
    obtain ⟨μ₀, hres, hg₀, _, hhalf, H⟩ := families δ
    obtain ⟨μ, hμ, ht⟩ := H k.val (by omega)
    have hres' : μ₀.comp jₒ = δ.obj.ρ := by
      simpa [inducing, jₒ, MonoidHom.comp_assoc] using
        congrArg (fun ρ ↦ ρ.comp a.toMonoidHom) hres
    exact ⟨⟨FDRep.of μ, (hP _).mpr hμ⟩, μ₀, hres', hg₀, hhalf, ht⟩
  have hresD {δ : 𝒞.FullSubcategory} (μ₀ : Representation ℂ Kc δ.obj)
      (hres : μ₀.comp jₒ = δ.obj.ρ) :
      (μ₀.comp (Nₒ).subtype).comp (Dₒ).subtype = δ.obj.ρ.comp dₒ.toMonoidHom := by
    rw [← hres]
    ext g v
    simp only [jₒ, dₒ, MonoidHom.comp_apply, MulEquiv.trans_apply, a.apply_symm_apply]
    rfl
  have hIso {μ μ' : P.FullSubcategory} {δ δ' : 𝒞.FullSubcategory}
      {k k' : Fin (r + 1)} : T₀ μ δ k → T₀ μ' δ' k' →
      (Nonempty (μ ≅ μ') ↔ Nonempty (δ ≅ δ') ∧ k = k') := by
    rintro ⟨μ₀, hres, hg₀, hhalf, ⟨t⟩⟩ ⟨μ₀', hres', hg₀', hhalf', ⟨t'⟩⟩
    have hμ := (hP μ.obj).mp μ.property
    have hμ' := (hP μ'.obj).mp μ'.property
    let π := (typeATwoRowFDRep n k.val).ρ.comp (wₒ).toMonoidHom
    let π' := (typeATwoRowFDRep n k'.val).ρ.comp (wₒ).toMonoidHom
    letI : IsIrreducible δ.obj.ρ := δ.property.1
    letI : IsIrreducible δ'.obj.ρ := δ'.property.1
    letI : IsIrreducible ((μ₀.comp (Nₒ).subtype).comp (Dₒ).subtype) := by
      rw [hresD μ₀ hres]
      exact (irreducible_comp_surjective_iff _ dₒ.surjective _).mpr δ.property.1
    letI : IsIrreducible ((μ₀'.comp (Nₒ).subtype).comp (Dₒ).subtype) := by
      rw [hresD μ₀' hres']
      exact (irreducible_comp_surjective_iff _ dₒ.surjective _).mpr δ'.property.1
    have hLift (u : Representation.Equiv δ.obj.ρ δ'.obj.ρ) :
        Nonempty (Representation.Equiv (μ₀.comp (Nₒ).subtype) (μ₀'.comp (Nₒ).subtype)) := by
      obtain ⟨hs₀, hl₀⟩ := hhalf
      obtain ⟨hs₀', hl₀'⟩ := hhalf'
      have H := intertwines_typeBCompact_of_half_level_cartan Co hpo inferInstance inferInstance
        μ₀ μ₀' hs₀ hs₀' hl₀ hl₀' u.toLinearEquiv.toLinearMap (by
          intro m v
          obtain ⟨x, rfl⟩ := a.surjective m
          change u.toIntertwiningMap (μ₀ (jₒ x) v) = μ₀' (jₒ x) (u.toIntertwiningMap v)
          simpa only [← hres, ← hres', MonoidHom.comp_apply] using
            u.toIntertwiningMap.isIntertwining δ.obj.ρ δ'.obj.ρ x v)
      exact ⟨Representation.Equiv.mk u.toLinearEquiv (fun g ↦ LinearMap.ext (H g.val))⟩
    constructor
    · rintro ⟨e⟩
      let a := representationEquivOfFDRepIso (P.ι.mapIso e)
      let aN := compactEquiv_comp a (Nₒ).subtype
      let aT := t.trans (aN.trans t'.symm)
      letI : IsIrreducible (typeATwoRowFDRep n k'.val).ρ :=
        typeBRightTwoRow_irreducible n k'.val (by omega)
      letI : Nontrivial (typeATwoRowFDRep n k'.val) :=
        IsSimpleModule.nontrivial ℂ[Equiv.Perm J] (Representation.asModule (typeATwoRowFDRep n k'.val).ρ)
      have hδ := nonempty_cartanEquiv_of_normalizerTensor_equiv Dₒ
        (μ₀.comp (Nₒ).subtype) (μ₀'.comp (Nₒ).subtype) π π' aT
      rw [hresD μ₀ hres, hresD μ₀' hres'] at hδ
      obtain ⟨aδ⟩ := (nonempty_representationEquiv_comp_mulEquiv_iff dₒ _ _).mp hδ
      obtain ⟨m⟩ := hLift aδ
      obtain ⟨s⟩ := nonempty_normalizerTensor_equiv_of_cartanEquiv Dₒ m π
      obtain ⟨aπ⟩ := (normalizerTensor_equiv_iff Dₒ (μ₀'.comp (Nₒ).subtype) π π').mp
        ⟨s.symm.trans aT⟩
      obtain ⟨ak⟩ := (nonempty_representationEquiv_comp_mulEquiv_iff wₒ _ _).mp ⟨aπ⟩
      exact ⟨⟨𝒞.isoMk (fdRepIsoOfRepresentationEquiv aδ)⟩,
        Fin.ext (typeATwoRowFDRep_degree_eq_of_equiv (typeAConsecutivePlaneEmbedding n)
          (by omega) (by omega) ak)⟩
    · rintro ⟨⟨eδ⟩, rfl⟩
      obtain ⟨m⟩ := hLift (representationEquivOfFDRepIso (𝒞.ι.mapIso eδ))
      obtain ⟨s⟩ := nonempty_normalizerTensor_equiv_of_cartanEquiv Dₒ m π
      have hN := t.symm.trans (s.trans t')
      have hμ₂ : HasTypeBRightCompactPlaneLevel Co hpo μ.obj.ρ 2 := μ.property.2.2
      have hμ₂' : HasTypeBRightCompactPlaneLevel Co hpo μ'.obj.ρ 2 := μ'.property.2.2
      obtain ⟨a⟩ := (typeBRightCompact_equiv_iff_normalizer Co hpo Eₛ hz hx μ.obj.ρ μ'.obj.ρ
        hμ.1 hμ'.1 hμ₂ hμ₂').mpr ⟨hN⟩
      exact ⟨P.isoMk (fdRepIsoOfRepresentationEquiv a)⟩
  obtain ⟨Fraw, hraw⟩ := exists_quotientEquiv_of_class_relation
    (isIsomorphicSetoid P.FullSubcategory) (isIsomorphicSetoid 𝒞.FullSubcategory)
    (⊥ : Setoid (Fin (r + 1))) T₀ hA hBD hIso
  let eClass := Equiv.prodCongr (Equiv.refl (GenuineFiniteCartanClasses Cc))
    (Setoid.quotientBotEquiv (α := Fin (r + 1)))
  let F₀ := Fraw.trans eClass
  obtain ⟨Ξ⟩ := exists_typeBRightCompactRowCoordinates Co hpo
  letI : CommGroup ↥M :=
    { (inferInstance : Group ↥M) with
      mul_comm := fun x y ↦ by
        apply Subtype.ext; apply Subtype.ext
        obtain ⟨a, ha⟩ := x.property.1
        obtain ⟨b, hb⟩ := y.property.1
        change x.val.val * y.val.val = y.val.val * x.val.val
        rw [ha, hb, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext i; exact mul_comm (a i) (b i) }
  have haz : a (Cc).z = (CΓ).z := by
    apply Subtype.ext; apply Subtype.ext
    rfl
  obtain ⟨label, c, hcprod, hcχ⟩ :=
    exists_orthogonalCartanSpinClassLabels Co hpo Eₛ hz hx Cc a haz hfull Ξ.e Ξ.he₀ Ξ.he₁
  let F := F₀.trans (Equiv.prodCongr label (Equiv.refl _))
  let N₀ := K ⊓ Subgroup.normalizer (A : Set G)
  have hN : N = N₀.comap C.proj := by
    change (K).comap C.proj ⊓ Subgroup.normalizer (((A).comap C.proj : Subgroup E) : Set E) =
      (K ⊓ Subgroup.normalizer (A : Set G)).comap C.proj
    rw [← Subgroup.comap_normalizer_eq_of_surjective A C.surjective, Subgroup.comap_inf]
  let f : ↥N →* typeBRightCompactNormalizer Co :=
    { toFun := fun g ↦ ⟨iN g, by
        change specialOrthogonalToSpecialLinear J ((Co).proj (iN g)) ∈ N₀
        rw [typeACompactOrthogonalCover_project_in_ambient]
        exact (show g.val ∈ N₀.comap C.proj from hN ▸ g.property)⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hw (g : ↥N) : typeBRightCompactWeylEquiv Co (QuotientGroup.mk (f g)) =
      w (QuotientGroup.mk g) := by
    change typeACompactNormalizerPermutation
      (typeBRightCompactMatrixNormalizerProjection Co (f g)) =
        typeACompactNormalizerPermutation ⟨C.proj g.val, _⟩
    congr 1
    exact Subtype.ext (typeACompactOrthogonalCover_project_in_ambient C (iN g))
  have hcprodK (H : Even (n + 1)) : iM (c H).val =
      ((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod := by
    apply Subtype.ext
    exact congrArg (Kc).subtype (hcprod H)
  refine ⟨U, id, Ξ.opp, Ξ.ho, Ξ.p, Ξ.h, Ξ.d, label, F, Ξ.e,
    fun H ↦ (c H).val, ?_, Ξ.hneg, Ξ.hinj, Ξ.hpos, Ξ.hsurj, Ξ.hanti,
    fun H ↦ ⟨r, by have := Ξ.hfix H; omega⟩,
    fun i ↦ ⟨Ξ.he₀ i, Ξ.he₁ i, Ξ.hd i⟩, hcprodK, hcχ, ?_⟩
  · intro i j hij; exact exists_typeA_planeIndexEquiv i j hij
  · intro δ hi hg k b
    letI : Representation.IsIrreducible δ.ρ := hi
    letI : Nontrivial δ := IsSimpleModule.nontrivial ℂ[Mc] (Representation.asModule δ.ρ)
    obtain ⟨μ₀, hres, hg₀, hi₀, hhalf, H⟩ := families ⟨δ, hi, hg⟩
    have hδ : μ₀.comp iM = δ.ρ := by
      rw [← hjₒ]
      simpa [inducing, jₒ, MonoidHom.comp_assoc] using
        congrArg (fun ρ ↦ ρ.comp a.toMonoidHom) hres
    obtain ⟨μ, hμ, ht, hk₀⟩ : ∃ (μ : FDRep ℂ Kc)
        (hμ : IsTypeBRightCompactPetite Co hpo μ.ρ),
        HasTypeBRightCompactTwoRowRestriction Co μ₀ k.val μ.ρ ∧
        (k.val = 0 → Nonempty (Representation.Equiv μ₀ μ.ρ)) := by
      by_cases hk : k.val = 0
      · have hpet₀ : IsTypeBRightCompactPetite Co hpo μ₀ := by
          obtain ⟨hs₀, hl₀⟩ := hhalf
          exact ⟨hg₀, hi₀, hs₀, hl₀.mono (by norm_num)⟩
        refine ⟨FDRep.of μ₀, by simpa only [FDRep.of_ρ'] using hpet₀, ?_,
          fun _ ↦ ⟨Representation.Equiv.refl μ₀⟩⟩
        rw [hk]
        exact ⟨Representation.TensorProduct.lid ℂ
          (μ₀.comp (typeBRightCompactNormalizer Co).subtype)⟩
      · obtain ⟨μ, hμ, ht⟩ := H k.val (by omega)
        exact ⟨FDRep.of μ, hμ, ht, fun h ↦ (hk h).elim⟩
    have hc₀ (H : Even (n + 1)) (v : δ) :
        μ₀ ((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod v =
          ((-Complex.I) ^ r * (if b.val then -1 else 1)) • v := by
      rw [← hcprodK H]
      exact (congrArg (fun ρ : Representation ℂ Mc δ ↦ ρ (c H).val v) hδ).trans
        (hcχ δ hi hg H v)
    obtain ⟨⟨hs₀, hwt₀⟩, ⟨hs, hwt⟩⟩ :=
      typeBRightCompactTwoRow_highestWeights Co hpo Eₛ hz hx hn Ξ μ₀ hg₀ hhalf b hc₀
        k.val (by omega) μ.ρ hμ ht
    let μ' : P.FullSubcategory := ⟨μ, (hP μ).mpr hμ⟩
    have hFk : F (Quotient.mk _ μ') = (b, k) := by
      change (Equiv.prodCongr label (Equiv.refl _)) (eClass (Fraw (Quotient.mk _ μ'))) = _
      rw [hraw μ' ⟨δ, hi, hg⟩ k ⟨μ₀, hδ, hg₀, hhalf, ht⟩]; rfl
    obtain ⟨t⟩ := ht
    let tA : Representation.Equiv
        (normalizerTensorRepresentation D (μ₀.comp iN)
          ((typeATwoRowFDRep n k.val).ρ.comp (w).toMonoidHom)) (μ.ρ.comp iN) :=
      normalizerTensorEquiv_pullback Dₒ D f wₒ.toMonoidHom (w).toMonoidHom hw
        (μ₀.comp (Nₒ).subtype) (typeATwoRowFDRep n k.val).ρ (μ.ρ.comp (Nₒ).subtype) t
    let d := (normalizerCartanIntersectionEquiv Ac Kc).trans
      (MulEquiv.subgroupCongr (inf_comm Kc Ac))
    have hiso := isotypic_of_normalizerTensor_equiv_comp_denominator D d iN iM
      (fun _ ↦ rfl) δ.ρ μ₀ hδ _ μ.ρ tA
    obtain ⟨m⟩ := nonempty_compactMultiplicity_equiv_dual_of_tensor hδ _ tA
    have hm : (compactMultiplicityRepresentation («A» := Ac) («K» := Kc)
        (μ := μ.ρ) hδ).Equiv ((typeATwoRowFDRep n k.val).ρ.comp (w).toMonoidHom) :=
      m.trans (by
      rw [dual_comp_mulEquiv]
      exact compactEquiv_comp (typeATwoRowFDRep_selfDual n k.val).symm (w).toMonoidHom)
    exact ⟨μ', hs, μ₀, hs₀, hδ, hFk, hhalf.choose_spec, hwt₀, hwt, hk₀, hiso, ⟨hm⟩, ⟨tA⟩⟩

end Langlands.RealCoveringGroups
