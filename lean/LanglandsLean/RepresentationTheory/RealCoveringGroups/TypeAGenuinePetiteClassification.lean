import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpinLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteClassBridge
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteMatrixFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteRotationKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteSpinSigns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteTensorTransport
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths

/-! # Genuine petite compact types for the double cover of the real special linear group

This is Lemma 12.2 of Adams, Barbasch, Paul, Trapa and Vogan.
-/

noncomputable section

open CategoryTheory LieAlgebra LieModule Matrix RootPairing
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra
    TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

open scoped SpecialLinearCofactor SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

local instance typeAPetiteClassificationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ} {E : Type*}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "G" => Matrix.SpecialLinearGroup J ℝ
local notation "Mat" => Matrix J J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "A" => specialLinearDiagonalCartan J
local notation "M" => A ⊓ K
local notation "B" => specialLinearUpperTriangularSubgroup J
local notation "θ" => typeAInverseTranspose («J» := J)
local notation "S" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(S j))
local notation "𝔤" j => GroupLieAlgebra (Iₗ j) G
local notation "Sₒ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥Sₒ)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E)
  (hp : IsCoveringMap (C.proj : E → (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)))

local notation "Co" => typeACompactOrthogonalCover C
local notation "hpo" => typeACompactOrthogonalCover_isCoveringMap C hp
local notation "Kc" => C.preimage K
local notation "Mc" => C.preimage M
local notation "Cc" => preimageCover C M
local notation "Ac" => C.preimage A
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
local notation "D" => Subgroup.subgroupOf Ac N
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ Kc)
local notation "iM" => Subgroup.inclusion (show Mc ≤ Kc from fun _ h ↦ h.2)
local notation "πK" => C.proj.comp (Subgroup.subtype (C.preimage K))
local notation "γ" => typeACoveredCompactPlaneRotation Co hpo
local notation "w" => coveredTypeACompactWeylEquiv C

private local instance : CompactSpace K := compactSpace_typeACompactCayley
private local instance : ChartedSpace (Fin n → ℝ) A := typeADiagonalChartedSpace
private local instance : LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ A := typeADiagonalLieGroup
private local instance (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
private local instance (j : J) : FiniteDimensional ℝ (𝔤 j) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(S j))
set_option backward.isDefEq.respectTransparency false in
private local instance (j : J) : CompleteSpace ↥(S j) := FiniteDimensional.complete ℝ _
private local instance : CompleteSpace Mat := FiniteDimensional.complete ℝ _
set_option backward.isDefEq.respectTransparency false in
private local instance : CompleteSpace ↥Sₒ := FiniteDimensional.complete ℝ _
private local instance : Finite (↥M) := finite_typeACompactCartanIntersection
private local instance : Finite Mc := finite_preimage_of_finite C M

private local instance {H : Type*} [Group H] (Y : FDRep ℂ H) : Module ℝ Y :=
  Module.restrictScalars ℝ ℂ Y
private local instance {H : Type*} [Group H] (Y : FDRep ℂ H) : IsScalarTower ℝ ℂ Y :=
  IsScalarTower.restrictScalars ℝ ℂ Y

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

set_option backward.isDefEq.respectTransparency false in
/-- The compact representation of the prescribed spin label and degree,
with its highest weight, inducing type, and Weyl multiplicity. -/
def TypeAGenuinePetiteDegreeWitness {ι : Type} (e : ι → U)
    [ChartedSpace ↥Sₒ Kc] [LieGroup Iₒ ∞ Kc]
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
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
  let j : J := 0
  obtain ⟨dₗ, hdₗ⟩ := exists_specialLinearCofactorLieEquiv_sl j
  letI : IsKilling ℝ (SpecialLinear.sl J ℝ) := isKilling_typeASpecialLinear
  letI : IsKilling ℝ (𝔤 j) := dₗ.symm.isKilling
  let a := typeADiagonalCartanIn dₗ
  letI : a.IsCartanSubalgebra := typeADiagonalCartanIn_isCartan dₗ
  letI : (typeADiagonalLieCartan («J» := J)).IsCartanSubalgebra := typeADiagonalLieCartan_isCartan
  letI : IsTriangularizable ℝ (typeADiagonalLieCartan («J» := J)) (SpecialLinear.sl J ℝ) :=
    isTriangularizable_typeADiagonalLieCartan
  letI : IsTriangularizable ℝ a (𝔤 j) :=
    isTriangularizable_comap_lieEquiv dₗ typeADiagonalLieCartan
  let Q := IsKilling.rootSystem a
  have hfull := typeACoveredCompactPlaneRotation_two_pi_eq_z Co hpo
  obtain ⟨e, φ, m, q, Δ, s, u, hCartan, hu, he, hφ, hγ, hZ, hdf, hm, hq, hmgen, hqgen, hw⟩ :=
    exists_typeACovered_matrix_root_family C hp hn j dₗ hdₗ hfull
  let γ' (α : a.root) (t : ℝ) := γ (e α) t
  let Z' : a.root → GroupLieAlgebra Iₒ Kc := Z ∘ e
  let w' := (w).trans u
  have hdifferent (i : Fin r) :
      typeAConsecutivePlaneEmbedding n (i, false) ≠ typeAConsecutivePlaneEmbedding n (i, true) :=
    fun H ↦ Bool.noConfusion (congrArg Prod.snd ((typeAConsecutivePlaneEmbedding n).injective H))
  choose α he₀ he₁ using fun i : Fin r ↦ he _ _ (hdifferent i)
  let f : Fin r → U := e ∘ α
  obtain ⟨opp, ho, p, h, d, hfix, hneg, hinj, hpos, hsurj, hanti, hd⟩ :=
    exists_typeACoveredCompact_paired_differential Co hpo f he₀ he₁
  obtain ⟨label, c, hcprod, hcχ⟩ := exists_typeA_genuineCartanClassLabels C hp hfull f he₀ he₁
  letI : Q.IsIrreducible := typeA_rootSystem_isIrreducible Δ s hCartan hn
  letI : Nonempty a.root := ⟨α ⟨0, by omega⟩⟩
  have hType : TauCeti.HasCartanType Q Δ (.A n) := ⟨s, hCartan⟩
  let form := Q.posRootForm ℤ
  have hlen (i l : a.root) : form.rootLength i = form.rootLength l :=
    Langlands.RootData.rootLength_eq_of_hasCartanType_isSimplyLaced Q Δ hType (by trivial) form i l
  letI : Q.IsNotG2 := Langlands.RootData.isNotG2_of_hasCartanType_ne_G2 Q Δ
    (by simpa [TauCeti.DynkinType.Valid] using hn) hType (by intro heq; cases heq)
  have hG₂ : IsEmpty Q.EmbeddedG2 := ⟨fun g₂ ↦ by
    have H := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := Q) g₂.long g₂.short
    rw [g₂.pairingIn_long_short] at H
    norm_num at H⟩
  obtain ⟨hρ, hρi, hθ, hθa⟩ := typeA_defining_cartan_involution j dₗ hdₗ
  have hiK : ContMDiff Iₒ (Iₗ j) ∞ πK := (hφ (α ⟨0, by omega⟩)).1
  have hAc (x y : A) : Commute (x : G) (y : G) := by
    apply Subtype.ext
    change (x.val.val : Mat) * y.val.val = y.val.val * x.val.val
    have hx : (x.val.val : Mat).IsDiag := (typeA_mem_diagonalCartan_iff_isDiag _).mp x.property
    have hy : (y.val.val : Mat).IsDiag := (typeA_mem_diagonalCartan_iff_isDiag _).mp y.property
    rw [← hx.diagonal_diag, ← hy.diagonal_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext fun i ↦ mul_comm _ _
  obtain ⟨F₀, _, hT, hF⟩ := typeA_petite_classes_of_matrix_root_family C K A j a
    typeA_cartanFixedSubgroup_eq_orthogonal.symm typeA_borelThetaIntersection_eq_diagonal.symm
    (isSubgroupLieAlgebra_typeADiagonal j dₗ hdₗ) hAc hp hiK hθ hθa hρ hρi φ γ' hφ hγ hZ
    (fun i ↦ typeASpecialLinearPlaneInclusion (e i))
    (fun i ↦ contMDiff_typeASpecialLinearPlaneInclusion_cofactor j (e i)) hdf
    m hm hmgen q hq hqgen Δ form hlen w' hw
  let W := typeATwoRowPetiteWeylObject Δ s hCartan u hu hG₂
  let L := typeATwoRowPetiteWeylClassEquiv Δ s hCartan u hu hG₂ (typeAConsecutivePlaneEmbedding n)
  let F := F₀.trans (Equiv.prodCongr label L.symm)
  refine ⟨a.root, e, opp, ho, p, h, d, label, F, α, fun H ↦ (c H).val,
    he, hneg, hinj, hpos, hsurj, hanti,
    fun H ↦ ⟨r, by have := hfix H; omega⟩, fun i ↦ ⟨he₀ i, he₁ i, hd i⟩, ?_, hcχ, ?_⟩
  · intro H
    apply Subtype.ext
    change (c H).val.val = (Kc).subtype
      ((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (f i) Real.pi)).prod
    rw [map_list_prod, List.map_map]
    exact hcprod H
  intro δ hi hg k b
  let δ' : (show ObjectProperty (FDRep ℂ Mc) from fun d ↦
      Representation.IsIrreducible d.ρ ∧ (Cc).IsGenuine d.ρ).FullSubcategory := ⟨δ, hi, hg⟩
  obtain ⟨μ, μ₀, hs₀, hδ, hlev₀, ⟨t⟩⟩ := hT δ' (W k)
  let hs := μ.property.2.2.choose
  have hlev : HasRepresentationLevelAtMost _ μ.obj.ρ hs Z' 2 := μ.property.2.2.choose_spec
  have hg₀ : (Co).IsGenuine μ₀ := by
    intro v
    have H := congrArg (fun ρ : Representation ℂ Mc δ ↦ ρ (Cc).z v) hδ
    exact H.trans (hg v)
  have hg₀' (i : Fin r) : μ₀ (γ (f i) Real.pi) * μ₀ (γ (f i) Real.pi) = -1 := by
    rw [← map_mul, ← typeACoveredCompactPlaneRotation_add Co hpo (f i) Real.pi Real.pi, ← two_mul,
      hfull]
    exact LinearMap.ext hg₀
  have hc₀ (H : Even (n + 1)) (v : δ) :
      μ₀ ((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (f i) Real.pi)).prod v =
        ((-Complex.I) ^ r * (if b.val then -1 else 1)) • v := by
    have Hprod := hcprod H
    have Hprod' : iM (c H).val = ((Finset.univ : Finset (Fin r)).toList.map
        (fun i ↦ γ (f i) Real.pi)).prod := by
      apply Subtype.ext
      change (c H).val.val = (Kc).subtype
        ((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (f i) Real.pi)).prod
      rw [map_list_prod, List.map_map]
      exact Hprod
    rw [← Hprod']
    exact (congrArg (fun ρ : Representation ℂ Mc δ ↦ ρ (c H).val v) hδ).trans (hcχ δ hi hg H v)
  letI : Representation.IsIrreducible δ.ρ := hi
  letI : Nontrivial (Representation.asModule δ.ρ) := IsSimpleModule.nontrivial ℂ[Mc] _
  letI : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  let neg := typeAPetiteLastNegative b
  have hlast (l : ℕ) (H : neg l = true) (i : J) : opp i ≠ i := by
    intro hi
    have Hodd := hfix ⟨i, hi⟩
    have Hne : ¬ Even (n + 1) := by
      rintro ⟨m, hm⟩
      omega
    simp [neg, typeAPetiteLastNegative, Hne] at H
  obtain ⟨x₀, hx₀, hsign₀⟩ :=
    exists_typeA_spin_signs_on_covered_planes Co hpo f he₀ he₁ hfull hn μ₀ hg₀ b hc₀ 0 (by omega)
  have hweight₀ := typeAGenuinePetite_spin_highestWeight_of_pseudospherical p opp ho h
    hneg hinj hpos hsurj hanti (neg 0) (hlast 0) d inferInstance μ₀ hs₀ (fun i t ↦ γ (f i) t)
    (fun i ↦ contMDiff_typeACoveredCompactPlaneRotation Co hpo (f i))
    (fun i ↦ typeACoveredCompactPlaneRotation_zero Co hpo (f i))
    (fun i ↦ typeACoveredCompactPlaneRotation_add Co hpo (f i))
    (fun i ↦ typeACoveredCompactPlaneRotation_four_pi Co hpo (f i))
    hd (fun i ↦ hlev₀.2 (α i)) hg₀' x₀ hx₀
    (fun i ↦ by simpa [neg, typeAPetiteLastNegative, and_assoc] using hsign₀ i)
  let weight (k : ℕ) (i : Fin r) := (typeAGenuinePetiteDoubledWeight r k (neg k) i : ℂ) / 2
  have hW₀ : HasPairedCompactHighestWeight p opp ho h d inferInstance μ₀ hs₀ (weight 0) :=
    ⟨x₀, hx₀, hweight₀.1, hweight₀.2⟩
  have hmult (μ' : (TypeAGenuinePetiteCompactObjects C hp e).FullSubcategory)
      (ht : Nonempty (Representation.Equiv
        (normalizerTensorRepresentation D (μ₀.comp iN) ((Representation.dual (W k).obj.ρ).comp w'.toMonoidHom))
        (μ'.obj.ρ.comp iN))) := hF μ' δ' (W k) μ₀ hs₀ hδ hlev₀ ht
  have hpull : (W k).obj.ρ.comp w'.toMonoidHom =
      (typeATwoRowFDRep n k.val).ρ.comp (w).toMonoidHom := by
    apply MonoidHom.ext
    intro g
    change (typeATwoRowFDRep n k.val).ρ (u.symm (u (w g))) =
      (typeATwoRowFDRep n k.val).ρ (w g)
    exact congrArg (typeATwoRowFDRep n k.val).ρ (u.symm_apply_apply (w g))
  have heqF (μ' : (TypeAGenuinePetiteCompactObjects C hp e).FullSubcategory)
      (H : F₀ (Quotient.mk _ μ') = (Quotient.mk _ δ', Quotient.mk _ (W k))) :
      F (Quotient.mk _ μ') = (b, k) := by
    exact (congrArg (Equiv.prodCongr label L.symm) H).trans
      (show (b, L.symm (L k)) = (b, k) from Prod.ext rfl (L.symm_apply_apply k))
  let eTensor := normalizerTensorEquiv D (μ₀.comp iN)
    (typeATwoRowDualPullbackEquiv (n := n) k.val u w)
  by_cases hk₀ : k.val = 0
  · obtain ⟨k, hk⟩ := k
    change k = 0 at hk₀
    subst k
    let μ' : (TypeAGenuinePetiteCompactObjects C hp e).FullSubcategory :=
      ⟨FDRep.of μ₀, hg₀, (by
        letI : Representation.IsIrreducible (μ₀.comp iM) := hδ.symm ▸ hi
        exact isIrreducible_of_restriction μ₀ iM),
        hs₀, hlev₀.mono (by norm_num)⟩
    let t' := eTensor.symm.trans (normalizerTensorTrivialEquiv D (μ₀.comp iN))
    obtain ⟨hF', hiso, hm'⟩ := hmult μ' ⟨t'⟩
    exact ⟨μ', hs₀, μ₀, hs₀, hδ, heqF μ' hF', hlev₀, hW₀, hW₀,
      fun _ ↦ ⟨Representation.Equiv.refl μ₀⟩, hiso, hpull ▸ hm',
      ⟨normalizerTensorTrivialEquiv D (μ₀.comp iN)⟩⟩
  · obtain ⟨k, hk⟩ := k
    change k ≠ 0 at hk₀
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
    let V := (twoRowDeletionKernel (ι := J) l).toSubmodule ⊗[ℂ] δ
    letI : Module ℝ V := Module.restrictScalars ℝ ℂ _
    letI : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ _
    obtain ⟨ν, hsν, ev, hν⟩ := exists_smooth_compact_extension_of_normalizerEquiv iN
      inferInstance (inferInstance : Module.Finite ℂ V) μ.obj.ρ hs _ (eTensor.trans t)
    have hlevν := (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hsν hs ev Z' 2).mpr hlev
    have hνg (i : Fin r) : ν (γ (f i) (2 * Real.pi)) = -1 := by
      apply LinearMap.ext
      intro v
      apply ev.injective
      let g := γ (f i) (2 * Real.pi)
      change ev (ν g v) = ev (-v)
      have hgz : g = (preimageCover C K).z := hZ (α i)
      exact (ev.toIntertwiningMap.isIntertwining ν μ.obj.ρ g v).trans
        ((congrArg (fun g ↦ μ.obj.ρ g (ev v)) hgz).trans
          ((μ.property.1 (ev v)).trans (ev.toLinearEquiv.map_neg v).symm))
    have hqw (i : Fin r) : w (QuotientGroup.mk (q (α i))) =
        typeAPlaneSwap (typeAConsecutivePlaneEmbedding n) i := by
      have hquarter := coveredTypeACompactWeylEquiv_quarter C (f i) (q (α i)) true (by
        simp only [if_true, hq (α i)]
        exact (typeACompactOrthogonalCover_project_in_ambient C (γ (f i) (Real.pi / 2))).symm.trans
          (congrArg (specialOrthogonalToSpecialLinear J)
            (typeACoveredCompactPlaneRotation_proj Co hpo (f i) (Real.pi / 2))))
      exact hquarter.trans (congrArg₂ Equiv.swap (he₀ i) (he₁ i))
    obtain ⟨x, hx, hsign⟩ :=
      exists_typeA_spin_signs_on_covered_planes Co hpo f he₀ he₁ hfull hn μ₀ hg₀ b hc₀ (l + 1) (by omega)
    have hνW : HasPairedCompactHighestWeight p opp ho h d inferInstance ν hsν (weight (l + 1)) :=
      typeAGenuinePetite_highestWeight_of_normalizerTensor_extension (by omega)
        (typeAConsecutivePlaneEmbedding n) p opp ho h hneg hinj hpos hsurj hanti
        (neg (l + 1)) (hlast (l + 1)) d D iN w inferInstance μ₀ hs₀ inferInstance ν hsν hν
        (fun i t ↦ γ (f i) t)
        (fun i ↦ contMDiff_typeACoveredCompactPlaneRotation Co hpo (f i))
        (fun i ↦ typeACoveredCompactPlaneRotation_zero Co hpo (f i))
        (fun i ↦ typeACoveredCompactPlaneRotation_add Co hpo (f i))
        (fun i ↦ typeACoveredCompactPlaneRotation_four_pi Co hpo (f i))
        hd (fun i ↦ hlev₀.2 (α i)) (fun i ↦ hlevν.2 (α i)) hνg hg₀' (q ∘ α)
        (fun i ↦ Subtype.ext (hq (α i))) hqw x hx hsign
    have hμW := HasPairedCompactHighestWeight.of_equiv p opp ho h d inferInstance ν hsν
      inferInstance μ.obj.ρ hs (weight (l + 1)) ev hνW
    obtain ⟨hF', hiso, hm'⟩ := hmult μ ⟨t⟩
    exact ⟨μ, hs, μ₀, hs₀, hδ, heqF μ hF', hlev₀, hW₀, hμW,
      fun H ↦ (hk₀ H).elim, hiso, hpull ▸ hm', ⟨eTensor.trans t⟩⟩

end Langlands.RealCoveringGroups
