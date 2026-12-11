import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteAlgebraicSplitCartanParametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalSpinProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactRetractCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinActualTableRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinFactorWeightTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelCartanIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.OriginalCompatibleTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalBasedQuarterTurns

/-! # Lemma 12.8 for the original split spin group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal
  LieModule LieGroups Module Matrix RealCoveringGroup Representation RootPairing
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity originalRealLieSimplicityAlgClosure
  isCartanSubalgebra_typeDDiagonalCartan isTriangularizable_typeDDiagonalCartan LieRing.ofAssociativeRing

private local instance {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) :
    TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ _
private local instance {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) :
    IsModuleTopology ℝ (CliffordAlgebra Q) := ⟨rfl⟩
private local instance {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) : IsTopologicalGroup (spinGroup Q) :=
  isTopologicalGroup_spinGroup Q
private local instance {H : Type*} [Group H] (V : FDRep ℂ H) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ _
private local instance {H : Type*} [Group H] (V : FDRep ℂ H) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ _

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "V" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "I" G:arg => 𝓘(ℝ, V G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (S ⟶ G.X)) (hθ : ∀ g, θ g = g ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : AlgebraicDoubleCover (S ⟶ G.X) E) (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

local notation "Gℝ" => (S ⟶ G.X)
local notation "𝔤" => GroupLieAlgebra (I G) Gℝ
local notation "K" => cartanFixedSubgroup θ
local notation "B[" B₀ "]" => subgroupSchemePoints G B₀ S
local notation "A[" B₀ "]" => borelThetaIntersection θ B[B₀]
local notation "M[" B₀ "]" => compactCartanIntersection θ B[B₀]
local notation "Kc" => C.preimage K
local notation "N[" B₀ "]" =>
  (Kc ⊓ Subgroup.normalizer ((C.preimage A[B₀]) : Set E) : Subgroup E)
local notation "D[" B₀ "]" => Subgroup.subgroupOf (C.preimage A[B₀]) N[B₀]

private local instance : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ (V G))
private local instance : CompleteSpace (V G) := FiniteDimensional.complete ℝ _
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
private local instance : IsAlgebraicGroup G.X.left (Spec R) := {
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance }

variable {n : ℕ}
local notation "J" => Fin (n + 2)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "Mat" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "W" => evenSignedPermutation («ι» := J)
local notation "P₊" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (1 : ℝ))
local notation "P₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "P₀" => QuadraticMap.weightedSumSquares ℝ
  (Sum.elim (fun _ : J ↦ (1 : ℝ)) (fun _ : J ↦ (-1 : ℝ)))
local notation "Sₒ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥Sₒ)

include hϑ hθ hc hp in
set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 24000000 in
/-- Lemma 12.8 of ABPTV. The genuine petite compact representations
on the original connected double cover of the split even spin group
are precisely the rows of Table 5. The Weyl action is the contravariant
multiplicity of Definition 10.5. The compact factors are expressed in
the oriented coordinates of the two definite spin groups.

Blueprint: unitary_shimura.type_d_genuine_petite
-/
theorem exists_original_typeD_genuine_petite_compact_classification
    (hn : 1 ≤ n) (e₀ : Gℝ ≃ₜ* spinGroup P₀)
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀) :
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A[B₀])
      (cK : ChartedSpace (Fin nK → ℝ) Kc),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A[B₀]) (hLK : LieGroup IK ∞ Kc) (hcomp : CompactSpace Kc),
      let := hLA
      let := hLK
      let := hcomp
      ∃ (hSimple : LieAlgebra.IsSimple ℝ 𝔤),
      let := hSimple
      let : IsKilling ℝ 𝔤 := inferInstance
      ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
        (hs : ContMDiff (I G) (I G) ∞ θ) (hsi : ContMDiff (I G) (I G) ∞ θ.symm),
      let := ha
      ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kc)
        (hR : IsNormalizedRootFamily (IG := I G) (IK := IK) (IA := IA)
          C B[B₀] K M[B₀] θ hs hsi a φ rot)
        (κ : (N[B₀] ⧸ D[B₀]) ≃* W),
      ∃ (t₂L : T2Space (spinGroup P₊)) (t₂R : T2Space (spinGroup P₋)),
      letI := t₂L
      letI := t₂R
      ∃ (CL : AlgebraicDoubleCover SO (spinGroup P₊))
        (CR : AlgebraicDoubleCover SO (spinGroup P₋))
        (hL : IsCoveringMap (CL.proj : spinGroup P₊ → SO))
        (hC : IsCoveringMap (CR.proj : spinGroup P₋ → SO))
        (e : (spinGroup P₊ × spinGroup P₋) ≃ₜ* Kc),
      (∀ x, (CL.proj x).val = LinearMap.toMatrixAlgEquiv'
        (spinVectorAction P₊ x : Module.End ℝ (J → ℝ))) ∧
      (∀ y, (CR.proj y).val = LinearMap.toMatrixAlgEquiv'
        (spinVectorAction P₋ y : Module.End ℝ (J → ℝ))) ∧
      e (CL.z, CR.z) = (preimageCover C K).z ∧
      (∀ g : N[B₀], ∃ v : orthogonalProductSplitNormalizer (Function.Embedding.refl J),
        v.val = (CL.proj.prodMap CR.proj)
            (e.symm ((Subgroup.inclusion inf_le_left : N[B₀] →* Kc) g)) ∧
        κ (QuotientGroup.mk g) = typeD_splitWeylAction v) ∧
      (∀ δ : FDRep ℂ (C.preimage M[B₀]),
        genuinePseudosphericalCartanRepresentations hR δ ↔
          Representation.IsIrreducible δ.ρ ∧ (preimageCover C M[B₀]).IsGenuine δ.ρ) ∧
      let Pet := (typeDSpinPetiteCompactObjects hR).FullSubcategory
      let Cart := (genuinePseudosphericalCartanRepresentations hR).FullSubcategory
      let Row (δ : Cart) (x : TypeDSpinTableFiveEntry (n + 1)) (mu : Pet) :=
        ∃ (μ₀ : Representation ℂ Kc δ.obj)
          (hs₀ : IsSmoothFiniteRepresentation («I» := IK) inferInstance μ₀)
          (hres : μ₀.comp (coveredCartanInclusion hR) = δ.obj.ρ),
          HasRepresentationLevelAtMost («I» := IK) _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
          TypeDSpinTableFiveShape CL hL CR hC e.toMulEquiv x mu.obj inferInstance μ₀ ∧
          IsIsotypicOfType ℂ[C.preimage M[B₀]]
            (Representation.asModule (mu.obj.ρ.comp (coveredCartanInclusion hR)))
            (Representation.asModule δ.obj.ρ) ∧
          Nonempty (Representation.Equiv (compactMultiplicityRepresentation («μ» := mu.obj.ρ) hres)
            ((typeDSpinWeylFDRep x.weylRow).ρ.comp κ.toMonoidHom))
      (∀ (δ : Cart) (u : TypeDSpinWeylRows (n + 1)),
        ∃ x : TypeDSpinTableFiveEntry (n + 1), x.weylRow = u ∧ ∃ mu : Pet, Row δ x mu) ∧
      (∀ x : TypeDSpinTableFiveEntry (n + 1), ∃ (δ : Cart) (mu : Pet), Row δ x mu) ∧
      (∀ mu : Pet, ∃ (δ : Cart) (x : TypeDSpinTableFiveEntry (n + 1)) (nu : Pet),
        Nonempty (mu ≅ nu) ∧ Row δ x nu) := by
  classical
  let B := B[B₀]
  let A := A[B₀]
  let M := M[B₀]
  let N := N[B₀]
  let D := D[B₀]
  let : CompleteSpace Mat := FiniteDimensional.complete ℝ _
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  let hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  let hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  letI : LieAlgebra.IsSimple ℝ 𝔤 :=
    isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hθ hc
  letI : IsKilling ℝ 𝔤 := inferInstance
  letI : IsKilling ℝ (typeD J ℝ) := isKilling_typeDMatrix
  letI : IsTopologicalGroup Gℝ := topologicalGroup_of_lieGroup (I G) ∞
  letI : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  obtain ⟨hconn, _, _⟩ := connectedSpace_and_nonempty_typeDLieEquiv_of_continuous_spin_iso
    (I G) (n + 2) (by omega) e₀
  letI := hconn
  have hSL (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
      (hs : ContMDiff (I G) (I G) ∞ θ) (hsi : ContMDiff (I G) (I G) ∞ θ.symm)
      (hneg : ∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤) = -(x : 𝔤))
      (i j : a.root) :
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j := by
    obtain ⟨_, _, x, u, _, _, _, _, hu, _, _⟩ := exists_typeDOriginalSpinPairedCoordinates
      G (n := n + 1) (by omega) ϑ hϑ θ hθ hc hs hsi e₀ a hneg
    obtain ⟨basis, _, hroots⟩ := exists_rootSetD_of_typeD_pairedRootWeights a x u hu
    obtain ⟨b, idx, hC, _⟩ := exists_typeD_base_with_signed_reflections
      (P := IsKilling.rootSystem a) (n := n) (by omega) basis hroots
    letI : Nonempty a.root := ⟨i⟩
    exact Langlands.RootData.rootLength_eq_of_hasCartanType_isSimplyLaced
      (IsKilling.rootSystem a) b (t := .D (n + 2)) ⟨idx, hC⟩
      (TauCeti.DynkinType.isSimplyLaced_D _) _ i j
  obtain ⟨P, hP, hT, hPB, hPθ⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA : A = subgroupSchemePoints G P S :=
    borelThetaIntersection_geometricBorel_eq_stable_splitTorus G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hPθ
  letI : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).1
  letI : Finite (C.preimage M) := finite_preimage_of_finite C M
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR, w, q, hq, hw, hneg, ht, hP₁⟩ :=
    exists_petite_parametrization_on_splitCartan_with_cartan_data G P hP hT ϑ hϑ θ hθ B hA hc C hp hSL
  letI := cA
  letI := cK
  letI := hLA
  letI := hLK
  letI := hcomp
  letI := ha
  letI := hR.2.2.2.2.1
  letI : ConnectedSpace Kc :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let Q := IsKilling.rootSystem a
  letI : Group ↥(IsKilling.rootSystem a).weylGroup := (IsKilling.rootSystem a).weylGroup.toGroup
  letI : Monoid ↥(IsKilling.rootSystem a).weylGroup :=
    (IsKilling.rootSystem a).weylGroup.toGroup.toMonoid
  letI : MulOne ↥(IsKilling.rootSystem a).weylGroup :=
    (IsKilling.rootSystem a).weylGroup.toGroup.toMulOneClass.toMulOne
  let form : Q.RootPositiveForm ℤ := Q.posRootForm ℤ
  have hlen' (i j : a.root) : form.form (Q.root i) (Q.root i) = form.form (Q.root j) (Q.root j) := by
    rw [← form.algebraMap_rootLength, ← form.algebraMap_rootLength, hSL a hs hsi hneg i j]
  letI : Q.IsNotG2 := Q.isNotG2_iff.mpr fun i j ↦ by
    have h := Q.pairingIn_pairingIn_mem_set_of_length_eq (B := form.toInvariantForm)
      (i := i) (j := j) (hlen' i j)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h ⊢
    omega
  obtain ⟨e, d, x, u, hF, hd, hθd, hx, hu, hform, hK⟩ :=
    exists_typeDOriginalSpinPairedCoordinates G (n := n + 1) (by omega) ϑ hϑ θ hθ hc hs hsi e₀ a hneg
  let f := typeDOriginalSpinVectorHom G e
  let emb := Function.Embedding.refl J
  let : Subsingleton {j : J // j ∉ Set.range emb} :=
    ⟨fun j _ ↦ False.elim (j.property ⟨j.val, rfl⟩)⟩
  let : Finite (MonoidHom.id Gℝ).ker := by
    rw [MonoidHom.ker_id]
    infer_instance
  obtain ⟨hmem', hdir'⟩ := originalSplitTorus_orthogonal_preimage_and_directions
    G P hP.1 hT («V» := V G)
    (MonoidHom.id Gℝ) contMDiff_id
    (by rw [homLieDifferential_id]; exact Function.bijective_id) emb d f hF
    (fun g ↦ (hform g).1) (fun g ↦ (hform g).2)
    (fun X ↦ by simpa only [homLieDifferential_id, ContinuousLinearMap.id_apply] using hd X) a ht x hx
  have hmem : ∀ g, g ∈ A ↔ (f g : Mat) ∈ orthogonalSplitCartanMatrices emb := by
    simpa only [hA, Subgroup.comap_id] using hmem'
  have hdir : ∀ t : J → ℝ, ∃ g : A, (f g.val : Mat).toBlocks₁₂ =
      orthogonalProductSplitDiagonal emb t := by
    intro t
    obtain ⟨g, hg⟩ := hdir' t
    have hgP : g.val ∈ subgroupSchemePoints G P S := g.property
    exact ⟨⟨g.val, hA.symm ▸ hgP⟩, hg⟩
  obtain ⟨SPos, SNeg, v, hpPos, hpNeg, hzPos, hzNeg, hxPos, hxNeg, hvz, hvF⟩ :=
    exists_typeDOriginalCoveredCompactProduct G (n := n + 1) (by omega)
      ϑ hϑ θ hθ hc e hK C hp
  have hdJ : 1 < Fintype.card J := by rw [Fintype.card_fin]; omega
  letI : PathConnectedSpace (spinGroup P₊) := pathConnectedSpace_definite_spinGroup 1 (Or.inl rfl) hdJ
  letI : PathConnectedSpace (spinGroup P₋) := pathConnectedSpace_definite_spinGroup (-1) (Or.inr rfl) hdJ
  obtain ⟨_, _, _, _, _, htPos, _⟩ := exists_definiteSpin_actualCover 1 (Or.inl rfl) hdJ
  obtain ⟨_, _, _, _, _, htNeg, _⟩ := exists_definiteSpin_actualCover (-1) (Or.inr rfl) hdJ
  letI := htPos
  letI := htNeg
  obtain ⟨E₁, g₁, t₁, tg₁, path₁, t₂₁, C₁, h₁, i₁, hi₁, hiz₁⟩ :=
    exists_typeA_doubleCover_of_orthogonalCover (n := n + 2) (by omega) SPos hpPos
  obtain ⟨E₂, g₂, t₂, tg₂, path₂, t₂₂, C₂, h₂, i₂, hi₂, hiz₂⟩ :=
    exists_typeA_doubleCover_of_orthogonalCover (n := n + 2) (by omega) SNeg hpNeg
  letI := g₁
  letI := t₁
  letI := tg₁
  letI := path₁
  letI := t₂₁
  letI := g₂
  letI := t₂
  letI := tg₂
  letI := path₂
  letI := t₂₂
  let L := C₁.preimage (specialLinearOrthogonalSubgroup J)
  let R₀ := C₂.preimage (specialLinearOrthogonalSubgroup J)
  let CL := typeACompactOrthogonalCover C₁
  let CR := typeACompactOrthogonalCover C₂
  let hL := typeACompactOrthogonalCover_isCoveringMap C₁ h₁
  let hC := typeACompactOrthogonalCover_isCoveringMap C₂ h₂
  let eL := i₁.symm
  let eR := i₂.symm
  letI : PathConnectedSpace L := i₁.surjective.pathConnectedSpace i₁.continuous
  letI : PathConnectedSpace R₀ := i₂.surjective.pathConnectedSpace i₂.continuous
  let ePair : (L × R₀) ≃ₜ* (spinGroup P₊ × spinGroup P₋) :=
    ⟨eL.toMulEquiv.prodCongr eR.toMulEquiv,
      (eL.continuous.comp continuous_fst).prodMk (eR.continuous.comp continuous_snd),
      (eL.symm.continuous.comp continuous_fst).prodMk (eR.symm.continuous.comp continuous_snd)⟩
  let E₀ := ePair.trans v
  have hzL : (eL CL.z : CliffordAlgebra P₊) = -1 := by rw [← hiz₁]; simpa [eL] using hzPos
  have hzR : (eR CR.z : CliffordAlgebra P₋) = -1 := by rw [← hiz₂]; simpa [eR] using hzNeg
  have hxL (x : L) : (CL.proj x).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction P₊ (eL x) : Module.End ℝ (J → ℝ)) := by
    rw [← hxPos, ← hi₁]
    simp [eL] <;> rfl
  have hxR (x : R₀) : (CR.proj x).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction P₋ (eR x) : Module.End ℝ (J → ℝ)) := by
    rw [← hxNeg, ← hi₂]
    simp [eR] <;> rfl
  have hz : E₀ (CL.z, CR.z) = (preimageCover C K).z := by
    rw [← hiz₁, ← hiz₂]
    change v (i₁.symm (i₁ SPos.z), i₂.symm (i₂ SNeg.z)) = _
    rw [i₁.symm_apply_apply, i₂.symm_apply_apply]
    exact hvz
  have hf (z : L × R₀) : (f (C.proj (E₀ z).val) : Mat) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) z) := by
    obtain ⟨u, v₀⟩ := z
    change (f (C.proj (v (eL u, eR v₀)).val) : Mat) = _
    rw [hvF]
    apply congrArg orthogonalProductBlockMatrix
    exact Prod.ext
      ((hi₁ (eL u)).symm.trans (congrArg CL.proj (i₁.apply_symm_apply u)))
      ((hi₂ (eR v₀)).symm.trans (congrArg CR.proj (i₂.apply_symm_apply v₀)))
  let c := (CL.proj.prodMap CR.proj).comp E₀.symm.toMulEquiv.toMonoidHom
  have hblock (g : Kc) : ((f.comp C.proj) g.val : Mat) = orthogonalProductBlockMatrix (c g) := by
    change (f (C.proj g.val) : Mat) =
      orthogonalProductBlockMatrix ((CL.proj.prodMap CR.proj) (E₀.symm g))
    exact (congrArg (fun y : Kc ↦ (f (C.proj y.val) : Mat))
      (E₀.apply_symm_apply g)).symm.trans (hf (E₀.symm g))
  let i := C.proj.comp (Kc).subtype
  have hφ (α : a.root) := (hR.2.2.2.2.2 α).1
  have hγ (α : a.root) := (hR.2.2.2.2.2 α).2.1
  let : ChartedSpace (V G) E := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (I G) ∞ E := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hi : ContMDiff IK (I G) ∞ i :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom i (hp.continuous.comp continuous_subtype_val)
  have hExp (α : a.root) (t : ℝ) :
      (f (i (rot α t)) : Mat) = NormedSpace.exp (d (t • normalizedRootGenerator (φ α)) : Mat) := by
    have h := oneParameter_eq_lieGroupExp (hi.comp (hγ α).1)
      (by
        change i (rot α 0) = 1
        rw [(hγ α).2.1, map_one])
      (fun s u ↦ by
        change i (rot α (s + u)) = i (rot α s) * i (rot α u)
        rw [(hγ α).2.2.1, map_mul i]) t
    change i (rot α t) = lieGroupExp («I» := I G) (t •
      mfderiv 𝓘(ℝ, ℝ) (I G) (fun u ↦ i (rot α u)) 0 1) at h
    rw [(hγ α).2.2.2] at h
    rw [h, lieGroupExp_naturality f hF, units_val_lieGroupExp]
    change NormedSpace.exp (matrixGroupLieDifferential f hF
      (t • normalizedRootGenerator (φ α))) = _
    exact congrArg NormedSpace.exp (hd (t • normalizedRootGenerator (φ α)))
  obtain ⟨q₀, _, _⟩ := exists_typeA_planeIndexEquiv (0 : J) (1 : J) Fin.zero_ne_one
  obtain ⟨hPaired, _⟩ := typeD_projectedCurves_and_reference_planes i a θ hs hsi hneg
    φ hφ d hθd x hx u hu q₀ (fun α t ↦ c (rot α t))
    (fun α t ↦ (hblock (rot α t)).symm.trans (hExp α t))
  let Γ := typeDSpinPairedRotation CL CR hL hC
  have hcurves (α : a.root) : ∃ (e : (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J) (d c : ℝ),
      (d = 1 ∨ d = -1) ∧ (c = 1 ∨ c = -1) ∧ ∀ t, E₀.symm (rot α t) = Γ e d c t := by
    obtain ⟨p, s, hs, h⟩ := hPaired α
    have hcon : Continuous (fun t ↦ E₀.symm (rot α t)) :=
      E₀.symm.continuous.comp (hγ α).1.continuous
    have hzero : E₀.symm (rot α 0) = 1 := by rw [(hγ α).2.1, map_one]
    rcases h with h | h
    · refine ⟨p,1,s,Or.inl rfl,hs, ?_⟩
      exact congrFun (eq_typeDSpinPairedRotation_of_projection CL CR hL hC _ hcon hzero p 1 s
        (fun t ↦ by
          change c (rot α t) = (typeACompactPlaneRotation p (1 * t), typeACompactPlaneRotation p (s * t))
          simpa only [one_mul, orthogonalPairedPlaneRotation] using h t))
    · refine ⟨p,-1,-s,Or.inr rfl, ?_, ?_⟩
      · rcases hs with rfl | rfl <;> norm_num
      · exact congrFun (eq_typeDSpinPairedRotation_of_projection CL CR hL hC _ hcon hzero p (-1) (-s)
          (fun t ↦ by
            change c (rot α t) =
              (typeACompactPlaneRotation p ((-1) * t), typeACompactPlaneRotation p ((-s) * t))
            simpa only [one_mul, neg_one_mul, mul_neg, neg_mul, orthogonalPairedPlaneRotation] using h t))
  let κ := typeDSpinCoveredWeylEquiv C A K CL CR E₀.toMulEquiv f hmem hdir hf
  let Nₘ := orthogonalProductSplitNormalizer emb
  let Dₘ := (typeD_splitWeylAction («J» := J)).ker
  let κₘ := typeD_splitWeylEquiv («J» := J)
  let qₘ := κ.trans κₘ.symm
  have hκcoord (g : N) : ∃ v₀ : Nₘ,
      v₀.val = c ((Subgroup.inclusion inf_le_left : N →* Kc) g) ∧
      κ (QuotientGroup.mk g) = typeD_splitWeylAction v₀ := by
    let t := typeDSpinCoveredNormalizerEquiv C A K CL CR E₀.toMulEquiv f hmem hdir hf g
    exact ⟨(CL.proj.prodMap CR.proj).subgroupComap Nₘ t, rfl,
      typeDSpinCoveredWeylEquiv_mk C A K CL CR E₀.toMulEquiv f hmem hdir hf g⟩
  have hqₘ (g : N) (v₀ : Nₘ) :
      c (Subgroup.inclusion inf_le_left g) = v₀.val →
        qₘ (QuotientGroup.mk g) = QuotientGroup.mk v₀ := by
    intro h
    apply κₘ.injective
    change κₘ (κₘ.symm (κ (QuotientGroup.mk g))) = κₘ (QuotientGroup.mk v₀)
    obtain ⟨v, hv, hw⟩ := hκcoord g
    rw [κₘ.apply_symm_apply, hw, show v = v₀ from Subtype.ext (hv.trans h)] <;> rfl
  obtain ⟨basis, hbasis, hroots⟩ := exists_rootSetD_of_typeD_pairedRootWeights a x u hu
  obtain ⟨b, idx, hcart, hsimple⟩ :=
    exists_typeD_base_with_signed_reflections (P := Q) (n := n) (by omega) basis hroots
  let w₀ := evenSignedPermutationWeylEquiv_of_rootSetD Q basis hroots
  have hmemC (g : E) : g ∈ C.preimage A ↔ ((f.comp C.proj) g : Mat) ∈
      orthogonalSplitCartanMatrices emb := hmem _
  have hdirC (t : J → ℝ) : ∃ g : C.preimage A, ((f.comp C.proj) g.val : Mat).toBlocks₁₂ =
      orthogonalProductSplitDiagonal emb t := by
    obtain ⟨g, hg⟩ := hdir t
    obtain ⟨y, hy⟩ := C.surjective g.val
    have hyA : y ∈ C.preimage A := by
      change C.proj y ∈ A
      rw [hy]
      exact g.property
    exact ⟨⟨y, hyA⟩,
      (congrArg (fun z : Gℝ ↦ (f z : Mat).toBlocks₁₂) hy).trans hg⟩
  obtain ⟨z, hzq, hwq⟩ := exists_typeD_liftedQuarter_reflection_of_exponential
    i a θ hs hsi hneg φ hφ d x hx (C.preimage A) Kc (f.comp C.proj)
    hmemC hdirC c hblock (fun α ↦ rot α (Real.pi / 2)) (fun α ↦ hExp α (Real.pi / 2))
    qₘ hqₘ basis hbasis hroots
  have hqw (α : a.root) : (κ.trans w₀) (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α := by
    have he : q α = z α := Subtype.ext ((hq α).trans (hzq α).symm)
    rw [he]
    have h := congrArg (fun g : W ↦ w₀ g) (κₘ.apply_symm_apply (κ (QuotientGroup.mk (z α))))
    exact h.symm.trans (hwq α)
  have hw₀ : w = κ.trans w₀ := by
    have h := weylMulEquiv_eq_of_simple_reflections Q b (f := w.symm) (g := (κ.trans w₀).symm)
      (fun α ↦ (w.symm_apply_eq.mpr (hw α).symm).trans
        ((κ.trans w₀).symm_apply_eq.mpr (hqw α).symm).symm)
    exact congrArg MulEquiv.symm h
  have hTriple (ξ : FDRep ℂ Q.weylGroup) (hirr : Representation.IsIrreducible ξ.ρ)
      (hξ : IsPetiteWeylRepresentation Q b ξ.ρ) :
      ExcludesTripleSign ((ξ.ρ.comp w₀.toMonoidHom).comp (evenSignedUnsigned («I» := J))) := by
    letI := hirr
    exact typeD_excludesTripleSign_of_standardBase (P := Q) (b := b) (ρ := ξ.ρ) (n := n)
      (Nat.add_le_add_right hn 2) idx hcart w₀ hsimple hξ
  have hFull (α : a.root) : rot α (2 * Real.pi) = (preimageCover C K).z := by
    obtain ⟨p,d,c,hd,hc,h⟩ := hcurves α
    apply E₀.symm.injective
    calc
      E₀.symm (rot α (2 * Real.pi)) = Γ p d c (2 * Real.pi) := h _
      _ = (CL.z, CR.z) := typeDSpinPairedRotation_two_pi CL CR hL hC p d c hd hc
      _ = E₀.symm (E₀ (CL.z, CR.z)) := (E₀.symm_apply_apply _).symm
      _ = E₀.symm (preimageCover C K).z := congrArg E₀.symm hz
  have hall (δ : FDRep ℂ (C.preimage M)) : genuinePseudosphericalCartanRepresentations hR δ ↔
      Representation.IsIrreducible δ.ρ ∧ (preimageCover C M).IsGenuine δ.ρ := by
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hirr,hg⟩ ↦ ⟨⟨hirr, ?_⟩, hg⟩⟩
    intro α heigen
    obtain ⟨v, hv, hv₀⟩ := heigen.exists_hasEigenvector
    have hnegv : δ.ρ (prescribedRootElements hR α) v = -v := by
      simpa using Module.End.mem_eigenspace_iff.mp hv
    have hs : (prescribedRootElements hR α) * prescribedRootElements hR α = (preimageCover C M).z := by
      apply Subtype.ext
      change (rot α Real.pi : E) * (rot α Real.pi : E) = C.z
      exact congrArg (fun g : Kc ↦ (g : E)) (((hγ α).2.2.1 Real.pi Real.pi).symm.trans
        (by simpa only [← two_mul] using hFull α))
    have hvv : v = -v := by
      calc
        v = δ.ρ (prescribedRootElements hR α) (δ.ρ (prescribedRootElements hR α) v) := by
          rw [hnegv, map_neg, hnegv, neg_neg]
        _ = -v := by rw [← Module.End.mul_apply, ← map_mul, hs]; exact hg v
    exact hv₀ (by
      have he : (2 : ℂ) • v = 0 := by
        calc
          (2 : ℂ) • v = v + v := two_smul ℂ v
          _ = -v + v := congrArg (fun u ↦ u + v) hvv
          _ = 0 := neg_add_cancel v
      exact (smul_eq_zero.mp he).resolve_left two_ne_zero)
  let Cart := (genuinePseudosphericalCartanRepresentations hR).FullSubcategory
  let Pet := (typeDSpinPetiteCompactObjects hR).FullSubcategory
  let iN := Subgroup.inclusion (inf_le_left : N ≤ Kc)
  let iM := coveredCartanInclusion hR
  let Shape (δ : Cart) (row : TypeDSpinWeylRows (n + 1)) (mu : Pet)
      (μ₀ : Representation ℂ Kc δ.obj) :=
    ∃ label : TypeASpinLabel (n + 1), ∃ side : TypeDSpinFactor,
      TypeDSpinTableFiveShape CL hL CR hC E₀.toMulEquiv ⟨side,label,row⟩ mu.obj inferInstance μ₀
  obtain ⟨hActualRows, hActualTable⟩ :=
    exists_typeDSpinActualTableRow (H := Fin nK → ℝ) C₁ h₁ C₂ h₂ C A K E₀ hz f hmem hdir hf (by omega)
      eL eR hzL hzR hxL hxR rot (fun α ↦ (hγ α).1) (fun α ↦ (hγ α).2.1) hcurves
  have hRows (δ : Cart) (row : TypeDSpinWeylRows (n + 1)) :
      ∃ (mu : Pet) (μ₀ : Representation ℂ Kc δ.obj)
        (hs₀ : IsSmoothFiniteRepresentation («I» := IK) inferInstance μ₀),
        μ₀.comp iM = δ.obj.ρ ∧
        HasRepresentationLevelAtMost («I» := IK) _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
        Shape δ row mu μ₀ ∧
        Nonempty (Representation.Equiv
          (normalizerTensorRepresentation D (μ₀.comp iN)
            ((typeDSpinWeylFDRep row).ρ.comp κ.toMonoidHom)) (mu.obj.ρ.comp iN)) := by
    obtain ⟨label, side, mu, μ₀, hm, hm₀, hirr, hg, hres, hl, hl₀, hShape, T⟩ :=
      hActualRows δ.obj δ.property.1.1 δ.property.2 row
    exact ⟨⟨mu, hg, hirr, hm, hl⟩, μ₀, hm₀, hres, hl₀, ⟨label, side, hShape⟩, T⟩
  let eD : D ≃* C.preimage M := (normalizerCartanIntersectionEquiv (C.preimage A) Kc).trans
    (MulEquiv.subgroupCongr (inf_comm Kc (C.preimage A)))
  have heD (m : C.preimage M) : iN (D.subtype (eD.symm m)) = iM m := by
    apply Subtype.ext
    exact congrArg (fun x : C.preimage M ↦ (x : E)) (eD.apply_symm_apply m)
  have hResult (δ : Cart) (row : TypeDSpinWeylRows (n + 1)) (mu : Pet)
      (μ₀ : Representation ℂ Kc δ.obj) (hres : μ₀.comp iM = δ.obj.ρ)
      (T : Representation.Equiv (normalizerTensorRepresentation D (μ₀.comp iN)
        ((typeDSpinWeylFDRep row).ρ.comp κ.toMonoidHom)) (mu.obj.ρ.comp iN)) :
      IsIsotypicOfType ℂ[C.preimage M] (Representation.asModule (mu.obj.ρ.comp iM))
        (Representation.asModule δ.obj.ρ) ∧
      Nonempty (Representation.Equiv (compactMultiplicityRepresentation («μ» := mu.obj.ρ) hres)
        ((typeDSpinWeylFDRep row).ρ.comp κ.toMonoidHom)) := by
    letI : Representation.IsIrreducible δ.obj.ρ := δ.property.1.1
    let ρ := (typeDSpinWeylFDRep row).ρ
    refine ⟨isotypic_of_normalizerTensor_equiv_comp_denominator D eD iN iM heD
      δ.obj.ρ μ₀ hres _ mu.obj.ρ T, ?_⟩
    let : Finite ↥(C.preimage A[B₀] ⊓ C.preimage K : Subgroup E) :=
      inferInstanceAs (Finite (C.preimage M))
    obtain ⟨t⟩ := nonempty_compactMultiplicity_equiv_dual_of_tensor hres _ T
    let U := typeDSpinWeylFDRep_selfDual row
    refine ⟨t.trans (Representation.Equiv.mk U.symm.toLinearEquiv (fun g ↦ ?_))⟩
    change U.symm.toLinearEquiv.toLinearMap.comp
        (Module.Dual.transpose (ρ (κ g⁻¹))) = (ρ (κ g)).comp U.symm.toLinearEquiv.toLinearMap
    rw [map_inv κ g]
    exact U.symm.isIntertwining' (κ g)
  have hcoverL (g : spinGroup P₊) : CL.proj (eL.symm g) = SPos.proj g := by
    apply Subtype.ext
    rw [hxL, hxPos, eL.apply_symm_apply]
  have hcoverR (g : spinGroup P₋) : CR.proj (eR.symm g) = SNeg.proj g := by
    apply Subtype.ext
    rw [hxR, hxNeg, eR.apply_symm_apply]
  have hActualEquiv :
      (eL.symm.toMulEquiv.prodCongr eR.symm.toMulEquiv).trans E₀.toMulEquiv = v.toMulEquiv := by
    apply MulEquiv.ext
    intro g
    rcases g with ⟨gL, gR⟩
    change v (eL (eL.symm gL), eR (eR.symm gR)) = v (gL, gR)
    rw [eL.apply_symm_apply, eR.apply_symm_apply]
  have hShapeActual (x : TypeDSpinTableFiveEntry (n + 1)) (mu : FDRep ℂ Kc)
      {F : Type} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
      (hF : Module.Finite ℂ F) (μ₀ : Representation ℂ Kc F)
      (H : TypeDSpinTableFiveShape CL hL CR hC E₀.toMulEquiv x mu hF μ₀) :
      TypeDSpinTableFiveShape SPos hpPos SNeg hpNeg v.toMulEquiv x mu hF μ₀ := by
    have h := TypeDSpinTableFiveShape.comp_factorEquiv CL hL CR hC SPos hpPos SNeg hpNeg
      eL.symm eR.symm hcoverL hcoverR E₀.toMulEquiv x mu hF μ₀ H
    simpa only [hActualEquiv] using h
  have hActualProjection (g : Kc) :
      (CL.proj.prodMap CR.proj) (E₀.symm g) = (SPos.proj.prodMap SNeg.proj) (v.symm g) := by
    change (CL.proj (eL.symm (v.symm g).1), CR.proj (eR.symm (v.symm g).2)) = _
    exact Prod.ext (hcoverL _) (hcoverR _)
  have hActualCoordinates (g : N) :
      ∃ z : orthogonalProductSplitNormalizer (Function.Embedding.refl J),
        z.val = (SPos.proj.prodMap SNeg.proj) (v.symm (iN g)) ∧
        κ (QuotientGroup.mk g) = typeD_splitWeylAction z := by
    obtain ⟨z, hz, hκz⟩ := hκcoord g
    exact ⟨z, hz.trans (hActualProjection (iN g)), hκz⟩
  refine ⟨nA,nK,cA,cK,hLA,hLK,hcomp,inferInstance,a,ha,hs,hsi,φ,rot,hR,κ,
    inferInstance,inferInstance,SPos,SNeg,hpPos,hpNeg,v,
    hxPos,hxNeg,hvz,hActualCoordinates,hall, ?_, ?_, ?_⟩
  · intro δ row
    obtain ⟨mu, μ₀, hs₀, hres, hl, ⟨label, side, hShape⟩, ⟨T⟩⟩ := hRows δ row
    obtain ⟨hiso, hm⟩ := hResult δ row mu μ₀ hres T
    exact ⟨⟨side,label,row⟩, rfl, mu, μ₀, hs₀, hres, hl,
      hShapeActual _ _ _ _ hShape, hiso, hm⟩
  · intro x
    obtain ⟨deltaRep, hηi, hηg, nu, ν₀, hs, hs₀, hirr, hg, hres, hl, hl₀, hShape, ⟨T⟩⟩ :=
      hActualTable x
    let δ : Cart := ⟨deltaRep, (hall deltaRep).mpr ⟨hηi, hηg⟩⟩
    let mu : Pet := ⟨nu, hg, hirr, hs, hl⟩
    obtain ⟨hiso, hm⟩ := hResult δ x.weylRow mu ν₀ hres T
    exact ⟨δ, mu, ν₀, hs₀, hres, hl₀, hShapeActual _ _ _ _ hShape, hiso, hm⟩
  · intro mu
    have hP := hP₁ b
    unfold GenuinePetiteCompactParametrization at hP
    rcases hP with ⟨F, hF, _, hc⟩
    have hmu := hF mu
    rcases hmu with ⟨δ, ξ, mu₀, hm, hδ, hl, ⟨Tmu⟩⟩
    have hx := ξ.property.1
    let wQ := κ.symm.trans w
    let ξObj := ξ.obj
    let ξAction := ξObj.ρ
    let wHom := wQ.toMonoidHom
    let ρW : Representation ℂ W ξObj := by
      run_tac
        Lean.Elab.Tactic.withMainContext do
          let ctx ← Lean.getLCtx
          let some f := ctx.findFromUserName? `ξAction | throwError "Expected the root Weyl action"
          let some q := ctx.findFromUserName? `wHom | throwError "Expected the Weyl homomorphism"
          let ft ← Lean.Meta.whnf f.type
          let qt ← Lean.Meta.whnf q.type
          let fa := ft.getAppArgs
          let qa := qt.getAppArgs
          let .const _ fl := ft.getAppFn | throwError "Expected a monoid homomorphism"
          let .const _ ql := qt.getAppFn | throwError "Expected a monoid homomorphism"
          let composed := Lean.mkAppN (Lean.mkConst ``MonoidHom.comp [ql[0]!, ql[1]!, fl[1]!])
            #[qa[0]!, qa[1]!, fa[1]!, qa[2]!, qa[3]!, fa[3]!, f.toExpr, q.toExpr]
          let goal ← Lean.Elab.Tactic.getMainGoal
          goal.assign composed
          Lean.Elab.Tactic.replaceMainGoal []
    have wHomSurjective : Function.Surjective wHom := wQ.surjective
    let weylGroupInstance := (evenSignedPermutation («ι» := J)).toGroup
    let rootWeylGroupInstance := (IsKilling.rootSystem a).weylGroup.toGroup
    let scalarField : Field ℂ := inferInstance
    letI hIrredWeyl : Representation.IsIrreducible ρW := by
      run_tac
        Lean.Elab.Tactic.withMainContext do
          let lc ← Lean.getLCtx
          let getExpr := fun name ↦ ((lc.findFromUserName? name).get!).toExpr
          let qt ← Lean.Meta.whnf (← Lean.Meta.inferType (getExpr `wHom))
          let qa := qt.getAppArgs
          let actionType ← Lean.Meta.whnf (← Lean.Meta.inferType (getExpr `ξAction))
          let lin := actionType.getAppArgs[1]!.getAppArgs
          let carrier := lin[5]!
          let carrierAdd := match lin[7]! with
            | .proj _ _ x => x
            | x => x.getAppArgs.back!
          let carrierModule := lin[9]!
          let scalars := (← Lean.Meta.inferType (getExpr `scalarField)).getAppArgs[0]!
          let comparison := Lean.mkAppN
            (Lean.mkConst ``irreducible_comp_surjective_iff
              [Lean.Level.zero, Lean.Level.zero, Lean.Level.zero, Lean.Level.zero])
            #[scalars, qa[0]!, qa[1]!, carrier, getExpr `scalarField, getExpr `weylGroupInstance,
              getExpr `rootWeylGroupInstance, carrierAdd, carrierModule,
              getExpr `wHom, getExpr `wHomSurjective, getExpr `ξAction]
          let ab := (← Lean.Meta.whnf (← Lean.Meta.inferType comparison)).getAppArgs
          let proof := Lean.mkAppN (Lean.mkConst ``Iff.mpr)
            #[ab[0]!, ab[1]!, comparison, getExpr `hx]
          let goal ← Lean.Elab.Tactic.getMainGoal
          goal.assign proof
          Lean.Elab.Tactic.replaceMainGoal []
    have hwQ : wQ = w₀ := by
      apply MulEquiv.ext
      intro g
      change w (κ.symm g) = w₀ g
      have eq := DFunLike.congr_fun hw₀ (κ.symm g)
      exact eq.trans (congrArg w₀ (κ.apply_symm_apply g))
    have hPetite := ξ.property.2
    run_tac
      Lean.Elab.Tactic.withMainContext do
        let lc ← Lean.getLCtx
        let getExpr := fun name ↦ ((lc.findFromUserName? name).get!).toExpr
        let proof := Lean.mkAppN (getExpr `hTriple)
          #[getExpr `ξObj, getExpr `hx, getExpr `hPetite]
        let tp ← Lean.Meta.inferType proof
        let goal ← Lean.Elab.Tactic.getMainGoal
        let added ← goal.assert `hSign₀ tp proof
        let (_, remaining) ← added.intro1P
        Lean.Elab.Tactic.replaceMainGoal [remaining]
    rw [← hwQ] at hSign₀
    let rankMinusOne := n + 1
    have hRankWeyl : 2 ≤ rankMinusOne := Nat.add_le_add_right hn 1
    run_tac
      Lean.Elab.Tactic.withMainContext do
        let lc ← Lean.getLCtx
        let getExpr := fun name ↦ ((lc.findFromUserName? name).get!).toExpr
        let actionType ← Lean.Meta.whnf (← Lean.Meta.inferType (getExpr `ξAction))
        let lin := actionType.getAppArgs[1]!.getAppArgs
        let carrierAdd := match lin[7]! with
          | .proj _ _ x => x
          | x => x.getAppArgs.back!
        let proof := Lean.mkAppN (Lean.mkConst ``exists_typeDSpinWeylRow [Lean.Level.zero])
          #[getExpr `rankMinusOne, getExpr `hRankWeyl, lin[5]!, carrierAdd, lin[9]!,
            getExpr `ρW, getExpr `hIrredWeyl, getExpr `hSign₀]
        let tp ← Lean.Meta.inferType proof
        let goal ← Lean.Elab.Tactic.getMainGoal
        let added ← goal.assert `hWeyl tp proof
        let (_, remaining) ← added.intro1P
        Lean.Elab.Tactic.replaceMainGoal [remaining]
    rcases hWeyl with ⟨row, ⟨U⟩⟩
    have hRow := hRows δ row
    rcases hRow with ⟨nu, ν₀, hs₀, hres, hlev, ⟨label, side, hShape⟩, ⟨T⟩⟩
    let ρ := (typeDSpinWeylFDRep row).ρ
    let dualEq := Classical.choice (nonempty_dual_representationEquiv U.symm)
    let rowEq := dualEq.trans (typeDSpinWeylFDRep_selfDual row).symm
    run_tac
      Lean.Elab.Tactic.withMainContext do
        let ctx ← Lean.getLCtx
        let mut goal ← Lean.Elab.Tactic.getMainGoal
        for (witness, name) in [(`Tmu, `quotientAction), (`T, `rowQuotientAction)] do
          let some t := ctx.findFromUserName? witness | throwError "Expected the tensor equivalence"
          let some tensor := t.type.find? (fun e ↦ e.getAppFn.isConstOf ``normalizerTensorRepresentation)
            | throwError "Expected the normalizer tensor representation"
          let σ := tensor.getAppArgs.back!
          let tp ← Lean.Meta.inferType σ
          let added ← goal.define name tp σ
          let (_, remaining) ← added.intro1P
          goal := remaining
        Lean.Elab.Tactic.replaceMainGoal [goal]
    let quotientGroup : Group (N ⧸ D) := inferInstance
    let quotientMonoid := quotientGroup.toMonoid
    let quotientRootHom := w.toMonoidHom
    let rowLinearEquiv := rowEq.toLinearEquiv
    run_tac
      Lean.Elab.Tactic.withMainContext do
        let ctx ← Lean.getLCtx
        let getExpr := fun name ↦ ((ctx.findFromUserName? name).get!).toExpr
        let tp ← Lean.Meta.whnf (← Lean.Meta.inferType (getExpr `rowEq))
        let qa ← Lean.Meta.whnf (← Lean.Meta.inferType (getExpr `quotientAction))
        let aa := tp.getAppArgs
        let .const _ ls := tp.getAppFn | throwError "Expected a representation equivalence"
        let .const _ qls := qa.getAppFn | throwError "Expected the quotient representation"
        let levels := [ls[0]!, qls[0]!, ls[2]!, ls[3]!]
        let args := #[aa[0]!, qa.getAppArgs[0]!, aa[2]!, aa[3]!, aa[4]!,
          getExpr `quotientMonoid, aa[6]!, aa[7]!, aa[8]!, aa[9]!,
          getExpr `quotientAction, getExpr `rowQuotientAction]
        let eqType := Lean.mkAppN (Lean.mkConst ``Representation.Equiv levels) args
        let sort ← Lean.Meta.inferType eqType
        let goal ← Lean.Elab.Tactic.getMainGoal
        let added ← goal.define `rowEquivType sort eqType
        let (_, remaining) ← added.intro1P
        Lean.Elab.Tactic.replaceMainGoal [remaining]
    have hIntertwine (g : N ⧸ D) :
        rowLinearEquiv.toLinearMap.comp (quotientAction g) =
          (rowQuotientAction g).comp rowLinearEquiv.toLinearMap := by
      have h := rowEq.isIntertwining' (κ g)
      have dualPullback {L H F : Type} [Group L] [Group H] [AddCommGroup F] [Module ℂ F]
          (q : (N ⧸ D) ≃* L) (r : (N ⧸ D) →* H) (σ : Representation ℂ H F) (y : N ⧸ D) :
          (Representation.dual (σ.comp (r.comp q.symm.toMonoidHom))) (q y) =
            (Representation.dual σ) (r y) := by
        simp only [Representation.dual_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          map_inv, q.symm_apply_apply]
      run_tac
        Lean.Elab.Tactic.withMainContext do
          let ctx ← Lean.getLCtx
          let getExpr := fun name ↦ ((ctx.findFromUserName? name).get!).toExpr
          let actionType ← Lean.Meta.whnf (← Lean.Meta.inferType (getExpr `ξAction))
          let homType ← Lean.Meta.whnf (← Lean.Meta.inferType (getExpr `wHom))
          let lin := actionType.getAppArgs[1]!.getAppArgs
          let carrierAdd := match lin[7]! with
            | .proj _ _ x => x
            | x => x.getAppArgs.back!
          let proof := Lean.mkAppN (getExpr `dualPullback)
            #[homType.getAppArgs[0]!, actionType.getAppArgs[0]!, lin[5]!,
              getExpr `weylGroupInstance, getExpr `rootWeylGroupInstance,
              carrierAdd, lin[9]!, getExpr `κ, getExpr `quotientRootHom, getExpr `ξAction, getExpr `g]
          let goal ← Lean.Elab.Tactic.getMainGoal
          let (_, remaining) ← goal.note `dualAt proof
          Lean.Elab.Tactic.replaceMainGoal [remaining]
      have hMap := congrArg (fun f ↦ rowLinearEquiv.toLinearMap.comp f) dualAt
      exact hMap.symm.trans h
    run_tac
      Lean.Elab.Tactic.withMainContext do
        let ctx ← Lean.getLCtx
        let getExpr := fun name ↦ ((ctx.findFromUserName? name).get!).toExpr
        let type ← Lean.Meta.whnf (getExpr `rowEquivType)
        let .const _ levels := type.getAppFn | throwError "Expected a representation equivalence"
        let value := Lean.mkAppN (Lean.mkConst ``Representation.Equiv.mk levels)
          ((type.getAppArgs.push (getExpr `rowLinearEquiv)).push (getExpr `hIntertwine))
        let goal ← Lean.Elab.Tactic.getMainGoal
        let added ← goal.define `rowEquiv type value
        let (_, remaining) ← added.intro1P
        Lean.Elab.Tactic.replaceMainGoal [remaining]
    let Tν := (normalizerTensorEquiv D (ν₀.comp iN) rowEquiv).trans T
    have hF₁ := (hc mu δ ξ mu₀ hm hδ hl ⟨Tmu⟩).1
    have hF₂ := (hc nu δ ξ ν₀ hs₀ hres hlev ⟨Tν⟩).1
    have hIso := Quotient.exact (F.injective (hF₁.trans hF₂.symm))
    obtain ⟨hiso, hm⟩ := hResult δ row nu ν₀ hres T
    exact ⟨δ, ⟨side,label,row⟩, nu, hIso, ν₀, hs₀, hres, hlev,
      hShapeActual _ _ _ _ hShape, hiso, hm⟩

end Langlands.RealCoveringGroups
