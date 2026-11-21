import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinCoveredNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactMultiplicityTarget
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalBasedQuarterTurns
import LanglandsLean.AlgebraicGroups.RootData.RecognizeTypeBRootSet

/-! The based Weyl quotient in the original type B compact product. -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule Matrix RealCoveringGroup RootPairing
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan

set_option quotPrecheck false

variable {G E L R : Type} [Group G] [Group E] [Group L] [Group R]
  {U H V H' : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] [FiniteDimensional ℝ U]
  [TopologicalSpace H] {I : ModelWithCorners ℝ U H}
  [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ V H'} {n : ℕ}

set_option hygiene false in
local notation "J" => Fin (n + 1)
set_option hygiene false in
local notation "P" => Unit ⊕ J
set_option hygiene false in
local notation "Mat" => Matrix (P ⊕ J) (P ⊕ J) ℝ
set_option hygiene false in
local notation "eB" => (Function.Embedding.inr : J ↪ P)
set_option hygiene false in
local notation "Nm" => orthogonalProductSplitNormalizer eB
set_option hygiene false in
local notation "𝔤" => GroupLieAlgebra I G
set_option hygiene false in
local notation "ℳ" => Matrix.specialOrthogonalGroup P ℝ × Matrix.specialOrthogonalGroup J ℝ
local notation "W[" A "," K "]" =>
  ↥(K ⊓ Subgroup.normalizer (A : Set _)) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set _))

local instance typeBPairedRootFinite : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ U)
local instance typeBPairedRootRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private local instance (priority := 2000) : TopologicalSpace Mat :=
  let N : NormedAddCommGroup Mat := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private local instance : CompleteSpace Mat := FiniteDimensional.complete ℝ _
private local instance : ChartedSpace Mat Matˣ := Units.instChartedSpace

section OriginalCompactProduct

variable
    [IsKilling ℝ (GroupLieAlgebra I G)] [IsKilling ℝ (typeB J ℝ)]
    (C : AlgebraicDoubleCover G E) (A K : Subgroup G)
    [TopologicalSpace (C.preimage K)] [ChartedSpace H' (C.preimage K)]
    [LieGroup I' ∞ (C.preimage K)] [CompactSpace (C.preimage K)]
    (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup P ℝ) L)
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)
    (F : G →* Matˣ) (hF : ContMDiff I 𝓘(ℝ, Mat) ∞ F)
    (c : K →* ℳ) (e : L × R ≃* C.preimage K)
    (hA : ∀ g, g ∈ A ↔ (F g : Mat) ∈ orthogonalSplitCartanMatrices eB)
    (hdir : ∀ t : J → ℝ, ∃ x : A, (F x.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal eB t)
    (hblock : ∀ k : K, (F k.val : Mat) = orthogonalProductBlockMatrix (c k))
    (he : ∀ x : L × R, c ((preimageCover C K).proj (e x)) = (CL.proj x.1, CR.proj x.2))
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' P J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
    (r : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hd : ∀ X, matrixGroupLieDifferential F hF X = (d X : Mat))
    (hx : ∀ X : a, (d (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal eB (x X))
        (orthogonalProductSplitDiagonal eB (x X))ᵀ 0)
    (hr : ∀ α (X : a), α.1 X = (r α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I ∞ θ.symm)
    (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : 𝔤) = -(X : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (γ : a.root → ℝ → C.preimage K)
    (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := I') a
      (C.proj.comp (C.preimage K).subtype) θ hθ hθi α (φ α))
    (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := I')
      (C.proj.comp (C.preimage K).subtype) (φ α) (γ α))

local notation "N" => C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E)
local notation "Q" => IsKilling.rootSystem a
local notation "p" => CL.proj.prodMap CR.proj
local notation "wₘ" => (orthogonalProductSplitWeylAction eB).comp ((p).subgroupComap Nm)

include hA hdir hblock he hd hx hr hneg hφ hγ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The signed permutation quotient furnished by the compact-product
normalizer comparison identifies the prescribed quarter turns with the
corresponding root reflections. -/
theorem exists_typeB_based_weyl_of_original_normalizerComparison
    (dN : ↥N ≃* (Nm).comap p) (u : W[C.preimage A, C.preimage K] ≃* SignedPermutation J)
    (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
    (hu : ∀ g : ↥N, u (QuotientGroup.mk g) = wₘ (dN g)) :
    ∃ (b : (Q).Base) (s : b.support ≃ J) (q : SignedPermutation J ≃* (Q).weylGroup)
      (v : a.root → ↥N),
      (∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (s i) (s j)) ∧
      (∀ i : b.support, q (typeBStandardSimpleReflection n (s i)) = weylGroup.ofIdx Q i) ∧
      (∀ α, (v α : E) = (γ α (Real.pi / 2) : E)) ∧
      (∀ α, (u.trans q) (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q α) := by
  classical
  let NL := K ⊓ Subgroup.normalizer (A : Set G)
  let pW := normalizerQuotientComapEquiv C.proj C.surjective A K
  let qB := pW.symm.trans u
  have hN : N = NL.comap C.proj := by
    change K.comap C.proj ⊓ Subgroup.normalizer (A.comap C.proj : Set E) = _
    rw [← Subgroup.comap_normalizer_eq_of_surjective A C.surjective, Subgroup.comap_inf]
  have hqB (g : NL) (v : Nm) (k : K) (hg : (k : G) = g.val) (hv : c k = v.val) :
      qB (QuotientGroup.mk g) = orthogonalProductSplitWeylAction eB v := by
    obtain ⟨l, hl⟩ := C.surjective g.val
    let lN : ↥N := ⟨l, by
      rw [hN, Subgroup.mem_comap, hl]
      exact g.property⟩
    have hq : pW (QuotientGroup.mk lN) = QuotientGroup.mk g :=
      congrArg QuotientGroup.mk (Subtype.ext hl)
    have hk : (preimageCover C K).proj ⟨l, lN.property.1⟩ = k :=
      Subtype.ext (hl.trans hg.symm)
    have he' : (p (dN lN).val) = c k := by
      rw [hdN]
      change (CL.proj (e.symm ⟨l, lN.property.1⟩).1,
        CR.proj (e.symm ⟨l, lN.property.1⟩).2) = c k
      rw [← he, e.apply_symm_apply, hk]
    calc
      qB (QuotientGroup.mk g) = u (QuotientGroup.mk lN) :=
        congrArg u (pW.symm_apply_eq.mpr hq.symm)
      _ = wₘ (dN lN) := hu lN
      _ = orthogonalProductSplitWeylAction eB v :=
        congrArg (orthogonalProductSplitWeylAction eB) (Subtype.ext (he'.trans hv))
  obtain ⟨b₀, hb₀, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x r hr
  obtain ⟨b, s, hb, hsimple⟩ := exists_based_hasCartanType_B_of_rootSetB Q (Nat.succ_pos n) b₀ hroots
  let q := signedPermutationWeylEquiv_of_rootSetB Q b₀ hroots
  let p₀ := MonoidHom.id G
  have hp₀ : ContMDiff I I ∞ p₀ := contMDiff_id
  have hpId (X : 𝔤) : LieGroups.homLieDifferential (I := I) («J» := I) p₀ X = X :=
    DFunLike.congr_fun (LieGroups.homLieDifferential_id (I := I)) X
  have hp₀s : Function.Surjective (LieGroups.homLieDifferential (I := I) («J» := I) p₀) :=
    fun X ↦ ⟨X, hpId X⟩
  have hdp (X : 𝔤) : matrixGroupLieDifferential F hF X =
      (d (LieGroups.homLieDifferential (I := I) («J» := I) p₀ X) : Mat) := by
    rw [hpId, hd]
  let k (α : a.root) := C.proj.subgroupComap K (γ α (Real.pi / 2))
  have hReflection := exists_typeB_prescribedQuarter_reflection_of_projection (n := n)
    (C.proj.comp (C.preimage K).subtype) a θ hθ hθi hneg φ hφ γ hγ d x hx
    p₀ hp₀ Function.injective_id hp₀s F hF hdp A hA hdir K.subtype c hblock k (fun _ ↦ rfl)
  dsimp only at hReflection
  rw [Subgroup.range_subtype] at hReflection
  obtain ⟨w, hw, hreflect⟩ := hReflection qB hqB b₀ hb₀ hroots
  let v (α : a.root) : ↥N := ⟨(γ α (Real.pi / 2) : E), by
    rw [hN, Subgroup.mem_comap]
    exact (hw α).symm ▸ (w α).property⟩
  have hProj (α : a.root) : pW (QuotientGroup.mk (v α)) = QuotientGroup.mk (w α) :=
    congrArg QuotientGroup.mk (Subtype.ext (hw α).symm)
  refine ⟨b, s, q, v, hb, ?_, fun _ ↦ rfl, ?_⟩
  · exact signedPermutationWeylEquiv_of_rootSetB_simple Q b₀ hroots b s hsimple
  · intro α
    have h := hreflect α
    change q (u (pW.symm (QuotientGroup.mk (w α)))) = _ at h
    rwa [← hProj α, pW.symm_apply_apply] at h

include hA hdir hblock he hd hx hr hneg hφ hγ in
set_option backward.isDefEq.respectTransparency false in
/-- The signed permutation action from the original compact product
identifies the original quarter turns with the corresponding root
reflections, for the simple base selected by the same coordinates. -/
theorem exists_typeB_based_weyl_of_original_compactProduct :
    ∃ (dN : ↥N ≃* (Nm).comap p) (u : W[C.preimage A, C.preimage K] ≃* SignedPermutation J)
      (b : (Q).Base) (s : b.support ≃ J) (q : SignedPermutation J ≃* (Q).weylGroup)
      (v : a.root → ↥N),
      (∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩) ∧
      (wₘ).ker.comap dN.toMonoidHom = (C.preimage A).subgroupOf N ∧
      (∀ g : ↥N, u (QuotientGroup.mk g) = wₘ (dN g)) ∧
      (∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (s i) (s j)) ∧
      (∀ i : b.support, q (typeBStandardSimpleReflection n (s i)) = weylGroup.ofIdx Q i) ∧
      (∀ α, (v α : E) = (γ α (Real.pi / 2) : E)) ∧
      (∀ α, (u.trans q) (QuotientGroup.mk (v α)) = weylGroup.ofIdx Q α) := by
  obtain ⟨dN, u, hdN, hker, hu⟩ :=
    exists_typeB_originalNormalizerComparison_of_compactProduct C A K F hA hdir CL CR c e hblock he
  obtain ⟨b, s, q, v, hCartan, hSimple, hv, hw⟩ :=
    exists_typeB_based_weyl_of_original_normalizerComparison C A K CL CR F hF c e hA hdir hblock he
      a d x r hd hx hr θ hθ hθi hneg φ γ hφ hγ dN u hdN hu
  exact ⟨dN, u, b, s, q, v, hdN, hker, hu, hCartan, hSimple, hv, hw⟩

end OriginalCompactProduct

section CompactProductMultiplicity

open Representation

variable (A K : Subgroup E)
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup P ℝ) L)
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)

local notation "N" => K ⊓ Subgroup.normalizer (A : Set E)
local notation "M" => A.subgroupOf N
local notation "p" => CL.proj.prodMap CR.proj
local notation "N₀" => (Nm).comap p
local notation "w₀" => (orthogonalProductSplitWeylAction eB).comp ((p).subgroupComap Nm)
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)

/-- The covering Cartan in the compact product maps onto the paired
diagonal-sign subgroup of the orthogonal normalizer. -/
theorem typeB_compactProductNormalizerProjection_map_cartan :
    (w₀).ker.map ((p).subgroupComap Nm) = (orthogonalProductSplitWeylAction eB).ker := by
  let t := (p).subgroupComap Nm
  change ((orthogonalProductSplitWeylAction eB).ker.comap t).map t = _
  exact Subgroup.map_comap_eq_self_of_surjective
    ((p).subgroupComap_surjective_of_surjective Nm (CL.surjective.prodMap CR.surjective)) _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- An identification of the multiplicity on the type B compact product
gives the full multiplicity of Definition 10.5 on the original compact
group, pulled back through the same signed Weyl quotient. -/
def typeB_compactMultiplicityEquiv_of_originalNormalizerComparison
    (e : L × R ≃* K)
    (dN : ↥N ≃* N₀) (u : W[A, K] ≃* SignedPermutation J)
    (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
    (hker : (w₀).ker.comap dN.toMonoidHom = M)
    (hu : ∀ g : ↥N, u (QuotientGroup.mk g) = w₀ (dN g))
    {F V F₀ V₀ X : Type*}
    [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup F₀] [Module ℂ F₀] [AddCommGroup V₀] [Module ℂ V₀]
    [AddCommGroup X] [Module ℂ X]
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K V)
    (hδ : κ.comp iM = δ)
    (κ₀ : Representation ℂ (L × R) F₀) (μ₀ : Representation ℂ (L × R) V₀)
    (eκ : κ.Equiv (κ₀.comp e.symm.toMonoidHom)) (eμ : μ.Equiv (μ₀.comp e.symm.toMonoidHom))
    (σ : Representation ℂ (SignedPermutation J) X)
    (eRow : (normalizerMultiplicityRepresentation (w₀).ker
      (μ₀.comp (N₀).subtype) (κ₀.comp (N₀).subtype)).Equiv (σ.comp (QuotientGroup.kerLift w₀))) :
    (compactMultiplicityRepresentation (μ := μ) hδ).Equiv (σ.comp u.toMonoidHom) := by
  let d := dN.toMonoidHom
  have hmap : (M).map d = (w₀).ker := by
    rw [← hker]
    exact Subgroup.map_comap_eq_self_of_surjective dN.surjective _
  let q := QuotientGroup.map M (w₀).ker d ((Subgroup.map_le_iff_le_comap).mp hmap.le)
  let source := μ₀.comp (N₀).subtype
  let target := κ₀.comp (N₀).subtype
  have hSource : source.comp d =
      compactNormalizerTypeRestriction A K (μ₀.comp e.symm.toMonoidHom) := by
    apply MonoidHom.ext
    intro g
    exact congrArg μ₀ (hdN g)
  have hTarget : target.comp d =
      compactNormalizerTypeRestriction A K (κ₀.comp e.symm.toMonoidHom) := by
    apply MonoidHom.ext
    intro g
    exact congrArg κ₀ (hdN g)
  have pullback : Representation.Equiv
      ((normalizerMultiplicityRepresentation (w₀).ker source target).comp q)
      (normalizerMultiplicityRepresentation M
        (compactNormalizerTypeRestriction A K (μ₀.comp e.symm.toMonoidHom))
        (compactNormalizerTypeRestriction A K (κ₀.comp e.symm.toMonoidHom))) := by
    rw [← hSource, ← hTarget]
    exact normalizerMultiplicityEquiv_comp_of_map_eq M (w₀).ker d hmap source target
  have row : Representation.Equiv
      ((normalizerMultiplicityRepresentation (w₀).ker source target).comp q)
      (σ.comp u.toMonoidHom) := by
    refine Representation.Equiv.mk eRow.toLinearEquiv (fun w ↦ ?_)
    refine QuotientGroup.induction_on w (fun g ↦ ?_)
    change eRow.toLinearMap.comp (normalizerMultiplicityRepresentation (w₀).ker source target
      (QuotientGroup.mk (dN g))) = (σ (u (QuotientGroup.mk g))).comp eRow.toLinearMap
    rw [hu]
    exact eRow.isIntertwining' (QuotientGroup.mk (dN g))
  let eSource := compactMultiplicityRepresentationCongr hδ eμ
  let eTarget := compactMultiplicityRepresentation_targetEquivNormalizer A K δ κ
    (μ₀.comp e.symm.toMonoidHom) (κ₀.comp e.symm.toMonoidHom) hδ eκ
  exact eSource.trans (eTarget.trans (pullback.symm.trans row))

end CompactProductMultiplicity

end Langlands.RealCoveringGroups
