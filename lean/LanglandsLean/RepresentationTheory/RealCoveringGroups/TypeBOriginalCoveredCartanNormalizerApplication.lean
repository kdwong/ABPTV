import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoveredCartanComparisons
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCoveredProductGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizerMultiplicityData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRootFamilyCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinProductCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualNormalizerMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactNormalizerImage

/-!
# The original covering Cartan and its full compact normalizer

The denominator is the actual intersection of the actual covering Cartan
with its actual compact normalizer. All equivalences preserve inclusions,
the original short half-turn, and the original covering element. The
signed Weyl identification is compared on every prescribed root quarter.

Full unverified draft; see original-cartan-normalizer-application-proof.md.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieAlgebra.Orthogonal
  LieModule Matrix Module RealCoveringGroup Representation
open Langlands.AlgebraicGeometry Langlands.Tori Langlands.RootData
  Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open DoubleCoverDifference

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

section OriginalAlgebraicGroup

attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity originalRealLieSimplicityAlgClosure

local notation "ℝₐ" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E[" Y "]" => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "I[" Y "]" => 𝓘(ℝ, E[Y])
local notation "Lie[" Y "]" => GroupLieAlgebra I[Y] (Sℝ ⟶ Grp.X Y)

variable (G : Grp (Over (Spec ℝₐ))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] [IsKilling ℝ Lie[G]] [LieAlgebra.IsSimple ℝ Lie[G]]

local instance originalCoveredCartanApplicationFinite : FiniteDimensional ℝ Lie[G] :=
  inferInstanceAs (FiniteDimensional ℝ E[G])
local instance originalCoveredCartanApplicationTopologicalGroup :
    IsTopologicalGroup (Sℝ ⟶ G.X) := topologicalGroup_of_lieGroup I[G] ∞

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [ConnectedSpace E] [T2Space E]
  (C : AlgebraicDoubleCover (Sℝ ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (Sℝ ⟶ G.X)))
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ y, θ y = y ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  (hs : ContMDiff I[G] I[G] ∞ θ) (hi : ContMDiff I[G] I[G] ∞ θ.symm)
  (B : Subgroup (Sℝ ⟶ G.X))

variable {nA nK : ℕ}
  [ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ B)]
  [LieGroup 𝓘(ℝ, Fin nA → ℝ) ∞ (borelThetaIntersection θ B)]
  [ChartedSpace (Fin nK → ℝ) (C.preimage (cartanFixedSubgroup θ))]
  [LieGroup 𝓘(ℝ, Fin nK → ℝ) ∞ (C.preimage (cartanFixedSubgroup θ))]
  [CompactSpace (C.preimage (cartanFixedSubgroup θ))]

local notation "IK" => 𝓘(ℝ, Fin nK → ℝ)
local notation "IA" => 𝓘(ℝ, Fin nA → ℝ)
local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ

include hp hϑ hθ hc in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The original algebraic group, original Cartan intersection, prescribed
root rotations, and actual definite covers have the full covering Cartan
and compact-normalizer comparison. The original long and short endpoints,
all root reflections, and the full signed quotient are retained.

-/
theorem exists_typeBOriginalCoveredCartanNormalizerApplication
    (P : Subobject G) (hP : IsClosedSubgroupScheme G P)
    (hT : IsSplitTorus ℝ (P : Grp (Over (Spec ℝₐ))))
    (hA : A₀ = subgroupSchemePoints G P Sℝ)
    {n₀ : ℕ} [ChartedSpace (Fin n₀ → ℝ) K₀]
    [LieGroup 𝓘(ℝ, Fin n₀ → ℝ) ∞ K₀]
    (hK : ContMDiff 𝓘(ℝ, Fin n₀ → ℝ) I[G] ∞ (K₀).subtype)
    (a : LieSubalgebra ℝ Lie[G]) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Lie[G]]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Lie[G])
    (rot : a.root → ℝ → K̃)
    (hR : IsNormalizedRootFamily (IG := I[G]) («IK» := IK) («IA» := IA)
      C B K₀ M₀ θ hs hi a φ rot)
    (hproj : ContMDiff IK I[G] ∞ (C.proj.comp (K̃).subtype))
    (hCartan : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : Lie[G]) = -(X : Lie[G]))
    (f : a.root → RealSL 2 →* (Sℝ ⟶ G.X))
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] ∞ (f α))
    (hdf : ∀ α (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I[G] (f α) 1 v = φ α (sl2TangentLieEquiv v))
    {n : ℕ} (hn : 1 ≤ n) (eB : typeB (Fin (n + 1)) ℝ ≃ₗ⁅ℝ⁆ Lie[G])
    {L R : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [ConnectedSpace L] [T2Space L]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [ConnectedSpace R] [T2Space R]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hL : IsCoveringMap (CL.proj : L → _)) (hRight : IsCoveringMap (CR.proj : R → _)) :
    let T₀ := (P : Grp (Over (Spec ℝₐ)))
    let : IsClosedImmersion P.arrow.hom.hom.left := hP
    let : IsAffine T₀.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth T₀.X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec ℝₐ) := ⟨Over.w P.arrow.hom.hom⟩
    ∀ (eA : Lie[T₀] ≃ₗ[ℝ] a)
      (heA : let t : (Sℝ ⟶ T₀.X) →* (Sℝ ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op Sℝ)).hom
        ∀ X, (eA X : Lie[G]) = LieGroups.homLieDifferential (I := I[T₀]) («J» := I[G]) t X)
      (χ : a.root → CharacterGroup ℝₐ T₀)
      (hχ : ∀ α, IsAlgebraicAdjointWeight G.X.left T₀.X.left P.arrow.hom.hom.left
        (χ α) (φ α sl2E))
      (hχd : ∀ α X, characterTangentFunctional T₀ (χ α) X = α.1 (eA X))
      (κ : a.root → CocharacterGroup ℝₐ T₀)
      (hκd : ∀ α, eA (mfderiv 𝓘(ℝ, ℝ) I[T₀] (cocharacterRealMap (κ α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1),
      let J := Fin (n + 1)
      let T := Unit ⊕ J
      let Mat := Matrix (T ⊕ J) (T ⊕ J) ℝ
      let emb : J ↪ T := Function.Embedding.inr
      let Nm := orthogonalProductSplitNormalizer emb
      let Np := Nm.comap (CL.proj.prodMap CR.proj)
      let wp := typeBSpinProductWeylAction CL CR
      let Ds := (diagonalSignsToSpecialOrthogonal («ι» := J)).range
      let Pc := fiberProduct
        (doubleCoverPullback CL (specialOrthogonalFixExtraLine.comp Ds.subtype))
        (preimageCover CR Ds)
      ∃ (F : (Sℝ ⟶ G.X) →* Matˣ) (hF : ContMDiff I[G] 𝓘(ℝ, Mat) ∞ F)
        (d₀ : Lie[G] ≃ₗ⁅ℝ⁆ so' T J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
        (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
        (c : K₀ →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
        (e : L × R ≃ₜ* K̃) (α₀ : a.root)
        (d : Ñ ≃* Np) (u : Ñ ⧸ D̃ ≃* SignedPermutation J) (m : M̃ ≃* Pc)
        (w : SignedPermutation J ≃* (IsKilling.rootSystem a).weylGroup) (v : a.root → Ñ),
        (∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat)) ∧
        (∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ) ∧
        (∀ X : a, (d₀ (X : Lie[G]) : Mat) =
          Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal emb (x X))
            (orthogonalProductSplitDiagonal emb (x X))ᵀ 0) ∧
        (∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x X)))) ∧
        IsCoveringMap (c : K₀ → _) ∧ Function.Surjective c ∧
        (∀ k : K₀, (F k.val : Mat) = orthogonalProductBlockMatrix (c k)) ∧
        (∀ g, g ∈ A₀ ↔ (F g : Mat) ∈ orthogonalSplitCartanMatrices emb) ∧
        (∀ t : J → ℝ, ∃ g : A₀,
          (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal emb t) ∧
        (∀ k, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2)) ∧
        e (CL.z, 1) = rot α₀ Real.pi ∧ e (CL.z, CR.z) = (preimageCover C K₀).z ∧
        (∀ α : a.root,
          let form := (IsKilling.rootSystem a).posRootForm ℤ
          let Long := ∀ β, form.rootLength β ≤ form.rootLength α
          (Long → (rot α (2 * Real.pi) : E) = C.z) ∧
            (¬ Long → (rot α (2 * Real.pi) : E) = 1)) ∧
        (∀ g : Ñ, (d g).val = e.symm ⟨g.val, g.property.1⟩) ∧
        (wp.ker).comap d.toMonoidHom = D̃ ∧
        (∀ g : Ñ, u (QuotientGroup.mk g) = wp (d g)) ∧
        (∀ h : M̃, ((m h).val.1.val.2, (m h).val.2.val) =
          e.symm ⟨h.val, h.property.2⟩) ∧
        m (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR ∧
        m (preimageCover C M₀).z = typeBSpinCartanDiagonal CL CR ∧
        (∃ q : M̃ →* CR.preimage Ds, Function.Surjective q ∧
          (∀ h, (q h : R) = (m h).val.2.val) ∧
          (∀ h, q h = 1 ↔ h = 1 ∨ h = prescribedRootElements hR α₀) ∧
          q (preimageCover C M₀).z = (preimageCover CR Ds).z) ∧
        (∀ α, (v α).val = (rot α (Real.pi / 2)).val) ∧
        (∀ α, (u.trans w) (QuotientGroup.mk (v α)) =
          RootPairing.weylGroup.ofIdx (IsKilling.rootSystem a) α) ∧
        (∀ α, ((v α) ^ 2).val = (prescribedRootElements hR α : E)) ∧
        Finite M̃ ∧ Finite D̃ ∧ Finite Ñ := by
  classical
  intro T₀ _ _ _ _ eA heA χ hχ hχd κ hκd J T Mat emb Nm Np wp Ds Pc
  letI : ConnectedSpace (Sℝ ⟶ G.X) := C.surjective.connectedSpace hp.continuous
  letI : Smooth (G.X.left ↘ Spec ℝₐ) := inferInstanceAs (Smooth G.X.hom)
  letI : GeometricallyConnected (G.X.left ↘ Spec ℝₐ) :=
    inferInstanceAs (GeometricallyConnected G.X.hom)
  letI : ConnectedSpace K̃ :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  letI : ConnectedSpace K₀ := (preimageCover C K₀).surjective.connectedSpace
    (preimage_proj_isCoveringMap C K₀ hp).continuous
  letI : CompactSpace K₀ := cartanFixedSubgroup_compactSpace_of_compact_realForm
    G.X.left ϑ.hom.hom θ hθ hc
  letI : LocallyPathConnectedSpace K̃ := ChartedSpace.locallyPathConnectedSpace (Fin nK → ℝ) K̃
  letI : PathConnectedSpace K̃ := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  letI : IsKilling ℝ (typeB J ℝ) := isKilling_typeB
  have hprojection := exists_typeB_original_full_paired_compact_projection
    (V := Fin n₀ → ℝ) (n := n + 1) G ϑ hϑ θ hθ hc hs hi hK P hP hT
      (Nat.succ_pos n) eB a ha
  dsimp only at hprojection
  have hprojectionData := hprojection (by
      ext X
      constructor
      · rintro ⟨v, rfl⟩
        exact heA v ▸ (eA v).property
      · intro hX
        obtain ⟨v, hv⟩ := eA.surjective ⟨X, hX⟩
        exact ⟨v, (heA v).symm.trans (congrArg Subtype.val hv)⟩)
  obtain ⟨F, hF, d₀, x, u₀, c, _, hd₀, hθd, hx, hu₀, hcs, hcc, hblock, hmem₀, hdir₀⟩ :=
    hprojectionData
  have hmem (g : Sℝ ⟶ G.X) : g ∈ A₀ ↔ (F g : Mat) ∈ orthogonalSplitCartanMatrices emb := by
    rw [hA]
    exact hmem₀ g
  have hdir (s : J → ℝ) : ∃ g : A₀,
      (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal emb s := by
    obtain ⟨g, hg⟩ := hdir₀ s
    exact ⟨⟨g.val, by rw [hA]; exact g.property⟩, hg⟩
  obtain ⟨b₀, hb₀, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x u₀ hu₀
  obtain ⟨⟨α₀, hα₀, hshort⟩, hperiod⟩ := exists_typeB_original_shortEndpoint_and_periods
    (G := G) (C := C) (hp := hp) (ϑ := ϑ) (hϑ := hϑ) (θ := θ) (hθ := hθ) (hc := hc)
    (hs := hs) (hi := hi) (B := B) P hP hT hA a φ rot hR hproj hCartan ha
    f hf hdf hn b₀ hroots eA heA χ hχ hχd κ hκd
  have hφ (α : a.root) := (hR.2.2.2.2.2 α).1
  have hr (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hweight (X : a) : α₀.1 X = x X (Fin.last n) := by
    change (IsKilling.rootSystem a).root α₀ X = _
    rw [hα₀, hb₀]
  obtain ⟨e, he, hshortE, hdiag⟩ := exists_typeB_coverCompact_product_of_original_coordinates
    hn C hp θ hs hi a ha φ rot hφ hr F hF d₀ hd₀ hθd x hx u₀ hu₀ c hcc hcs hblock
    CL CR hL hRight α₀ (Fin.last n) hweight hshort hperiod
  obtain ⟨d, u, m, hd, hker, hu, hm⟩ :=
    exists_typeBOriginalCoveredCartanNormalizerComparison (CL := CL) (CR := CR)
      C A₀ K₀ F hmem hdir c e.toMulEquiv hblock he
  obtain ⟨w, v, hv, hw⟩ := exists_typeBOriginalCoveredQuarter_reflection_comparison
    (IG := I[G]) («IK» := IK) C A₀ K₀ CL CR F hF d₀ a x hd₀ hx u₀ hu₀
    θ hs hi ha φ hφ rot hr hmem hdir c hcs hblock e.toMulEquiv he d u hd hu
  have hms : m (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR := by
    apply typeBSpinProductCartan_pair_injective CL CR
    have H := hm (prescribedRootElements hR α₀)
    change ((m (prescribedRootElements hR α₀)).val.1.val.2,
      (m (prescribedRootElements hR α₀)).val.2.val) = e.symm (rot α₀ Real.pi) at H
    exact H.trans (by rw [← hshortE, e.symm_apply_apply]; rfl)
  have hmz : m (preimageCover C M₀).z = typeBSpinCartanDiagonal CL CR := by
    apply typeBSpinProductCartan_pair_injective CL CR
    have H := hm (preimageCover C M₀).z
    change ((m (preimageCover C M₀).z).val.1.val.2,
      (m (preimageCover C M₀).z).val.2.val) = e.symm (preimageCover C K₀).z at H
    exact H.trans (by rw [← hdiag, e.symm_apply_apply]; rfl)
  obtain ⟨q, hqs, hqval, hqker, hqz⟩ := typeBOriginalCoveredCartan_rightProjection_data
    (CL := CL) (CR := CR) C M₀ m (prescribedRootElements hR α₀) hms hmz
  have hhalf (α : a.root) : ((v α) ^ 2).val = (prescribedRootElements hR α : E) := by
    change (v α).val ^ 2 = (prescribedRootElements hR α : E)
    rw [hv, pow_two]
    have H := congrArg (fun k : K̃ ↦ (k : E))
      ((hr α).2.2.1 (Real.pi / 2) (Real.pi / 2))
    rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at H
    exact H.symm
  letI : Finite M₀ := (compactCartanIntersection_finite_and_sq_eq_one G P hP hT θ B hA).1
  letI : Finite M̃ := finite_preimage_of_finite C M₀
  let iD := typeBOriginalCoveredCartanDenominatorEquiv C A₀ K₀
  letI : Finite D̃ := Finite.of_equiv M̃ iD.symm.toEquiv
  letI : Finite ℤˣ := Finite.of_surjective (fun b : Bool ↦ if b then -1 else 1) (fun t ↦ by
    rcases Int.units_eq_one_or t with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩)
  letI : Finite (SignedPermutation J) :=
    Finite.of_equiv ((J → ℤˣ) × Equiv.Perm J) SemidirectProduct.equivProd.symm
  letI : Finite (Ñ ⧸ D̃) := Finite.of_equiv (SignedPermutation J) u.symm.toEquiv
  let π := QuotientGroup.mk' D̃
  letI : Finite π.ker := by rw [QuotientGroup.ker_mk']; infer_instance
  have hfinN : Finite Ñ := (MonoidHom.finite_iff_finite_ker_range π).mpr
    ⟨inferInstance, inferInstance⟩
  exact ⟨F, hF, d₀, x, u₀, c, e, α₀, d, u, m, w, v,
    hd₀, hθd, hx, hu₀, hcc, hcs, hblock, hmem, hdir, he, hshortE, hdiag,
    hperiod, hd, hker, hu, hm, hms, hmz, ⟨q, hqs, hqval, hqker, hqz⟩, hv, hw, hhalf,
    inferInstance, inferInstance, hfinN⟩

end OriginalAlgebraicGroup

end Langlands.RealCoveringGroups
