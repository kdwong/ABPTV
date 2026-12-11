import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinCoveredNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactMultiplicityTarget
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalBasedQuarterTurns
/-! The based Weyl quotient in the original type B compact product. -/
noncomputable section
open LieAlgebra LieAlgebra.Orthogonal LieModule Matrix RealCoveringGroup RootPairing
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData
open scoped ContDiff Manifold Matrix.Norms.Operator
namespace Langlands.RealCoveringGroups
attribute [local instance] LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
set_option quotPrecheck false
variable {G E L R : Type} [Group G] [Group E] [Group L] [Group R] {U H V H' : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] [FiniteDimensional ℝ U]
  [TopologicalSpace H] {I : ModelWithCorners ℝ U H} [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G] [BoundarylessManifold I G] [T2Space G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'} {n : ℕ}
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
local notation "W[" A "," K "]" =>
  ↥(K ⊓ Subgroup.normalizer (A : Set _)) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer (A : Set _))
local instance typeBPairedRootFinite : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ U)
local instance typeBPairedRootRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩
private local instance (priority := 2000) : TopologicalSpace Mat :=
  let N : NormedAddCommGroup Mat := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
private local instance : CompleteSpace Mat := FiniteDimensional.complete ℝ _
private local instance : ChartedSpace Mat Matˣ := Units.instChartedSpace
section OriginalCompactProduct
variable [IsKilling ℝ ((GroupLieAlgebra I G))] [IsKilling ℝ (typeB (Fin (n + 1)) ℝ)] (C :
  AlgebraicDoubleCover G E) (A K : Subgroup G) [TopologicalSpace (C.preimage K)] [ChartedSpace H'
  (C.preimage K)] [LieGroup I' ∞ (C.preimage K)] [CompactSpace (C.preimage K)] (CL :
  AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ (Fin (n + 1))) ℝ) L) (CR :
  AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R) (F : G →* Matˣ) (hF :
  ContMDiff I 𝓘(ℝ, (Matrix ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin (n + 1))) ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin
  (n + 1))) ℝ)) ∞ F) (c : K →* (Matrix.specialOrthogonalGroup (Unit ⊕ (Fin (n + 1))) ℝ ×
  Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ)) (e : L × R ≃* C.preimage K) (hA : ∀ g, g ∈ A ↔ (F
  g : (Matrix ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin (n + 1))) ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin (n + 1))) ℝ))
  ∈ orthogonalSplitCartanMatrices ((Function.Embedding.inr : (Fin (n + 1)) ↪ (Unit ⊕ (Fin (n +
  1)))))) (hdir : ∀ t : (Fin (n + 1)) → ℝ, ∃ x : A, (F x.val : (Matrix ((Unit ⊕ (Fin (n + 1))) ⊕
  (Fin (n + 1))) ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin (n + 1))) ℝ)).toBlocks₁₂ =
  orthogonalProductSplitDiagonal ((Function.Embedding.inr : (Fin (n + 1)) ↪ (Unit ⊕ (Fin (n + 1)))))
  t) (hblock : ∀ k : K, (F k.val : (Matrix ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin (n + 1))) ((Unit ⊕ (Fin (n
  + 1))) ⊕ (Fin (n + 1))) ℝ)) = orthogonalProductBlockMatrix (c k)) (he : ∀ x : L × R, c
  ((preimageCover C K).proj (e x)) = (CL.proj x.1, CR.proj x.2)) (a : LieSubalgebra ℝ
  (GroupLieAlgebra I G)) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra I G)] (d :
  (GroupLieAlgebra I G) ≃ₗ⁅ℝ⁆ so' (Unit ⊕ (Fin (n + 1))) (Fin (n + 1)) ℝ) (x : a ≃ₗ[ℝ] ((Fin (n +
  1)) → ℝ)) (r : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB (Fin (n + 1)) ℝ)).root) (hd
  : ∀ X, matrixGroupLieDifferential F hF X = (d X : (Matrix ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin (n + 1)))
  ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin (n + 1))) ℝ))) (hx : ∀ X : a, (d (X : (GroupLieAlgebra I G)) :
  (Matrix ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin (n + 1))) ((Unit ⊕ (Fin (n + 1))) ⊕ (Fin (n + 1))) ℝ)) =
  Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal ((Function.Embedding.inr : (Fin (n + 1)) ↪
  (Unit ⊕ (Fin (n + 1))))) (x X)) (orthogonalProductSplitDiagonal ((Function.Embedding.inr : (Fin (n
  + 1)) ↪ (Unit ⊕ (Fin (n + 1))))) (x X))ᵀ 0) (hr : ∀ α (X : a), α.1 X = (r α).1
  (typeBDiagonalLinearEquiv (-(x X)))) (θ : MulAut G) (hθ : ContMDiff I I ∞ θ) (hθi : ContMDiff I I
  ∞ θ.symm) (hneg : ∀ X : a, mulAutDifferential θ hθ hθi (X : (GroupLieAlgebra I G)) = -(X :
  (GroupLieAlgebra I G))) (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra I G)) (γ :
  a.root → ℝ → C.preimage K) (hφ : ∀ α, IsNormalizedRootHom (IG := I) (IC := I') a (C.proj.comp
  (C.preimage K).subtype) θ hθ hθi α (φ α)) (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := I')
  (C.proj.comp (C.preimage K).subtype) (φ α) (γ α))
local notation "N" => C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E)
local notation "Q" => IsKilling.rootSystem a
local notation "p" => CL.proj.prodMap CR.proj
local notation "wₘ" => (orthogonalProductSplitWeylAction eB).comp ((p).subgroupComap Nm)
include hA hdir hblock he hd hx hr hneg hφ hγ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The signed permutation quotient furnished by the compact-product normalizer comparison
identifies the prescribed quarter turns with the corresponding root reflections. -/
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
  let pW := normalizerQuotientComapEquiv C.proj C.surjective A K; let qB := pW.symm.trans u
  have hN : N = NL.comap C.proj := by
    change K.comap C.proj ⊓ Subgroup.normalizer (A.comap C.proj : Set E) = _
    rw [← Subgroup.comap_normalizer_eq_of_surjective A C.surjective, Subgroup.comap_inf]
  have hqB (g : NL) (v : Nm) (k : K) (hg : (k : G) = g.val) (hv : c k = v.val) :
      qB (QuotientGroup.mk g) = orthogonalProductSplitWeylAction eB v := by
    obtain ⟨l, hl⟩ := C.surjective g.val
    let lN : ↥N := ⟨l, by rw [hN, Subgroup.mem_comap, hl]; exact g.property⟩
    have hq : pW (QuotientGroup.mk lN) = QuotientGroup.mk g :=
      congrArg QuotientGroup.mk (Subtype.ext hl)
    have hk : (preimageCover C K).proj ⟨l, lN.property.1⟩ = k := Subtype.ext (hl.trans hg.symm)
    have he' : (p (dN lN).val) = c k := by
      rw [hdN]
      change (CL.proj (e.symm ⟨l, lN.property.1⟩).1, CR.proj (e.symm ⟨l, lN.property.1⟩).2) = c k
      rw [← he, e.apply_symm_apply, hk]
    calc
      qB (QuotientGroup.mk g) = u (QuotientGroup.mk lN) := congrArg u (pW.symm_apply_eq.mpr hq.symm)
      _ = wₘ (dN lN) := hu lN
      _ = orthogonalProductSplitWeylAction eB v :=
        congrArg (orthogonalProductSplitWeylAction eB) (Subtype.ext (he'.trans hv))
  obtain ⟨b₀, hb₀, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights a x r hr
  obtain ⟨b, s, hb, hsimple⟩ := exists_based_hasCartanType_B_of_rootSetB Q (Nat.succ_pos n) b₀ hroots
  let q := signedPermutationWeylEquiv_of_rootSetB Q b₀ hroots; let p₀ := MonoidHom.id G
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
  dsimp only at hReflection; rw [Subgroup.range_subtype] at hReflection
  obtain ⟨w, hw, hreflect⟩ := hReflection qB hqB b₀ hb₀ hroots
  let v (α : a.root) : ↥N := ⟨(γ α (Real.pi / 2) : E), by
    rw [hN, Subgroup.mem_comap]; exact (hw α).symm ▸ (w α).property⟩
  have hProj (α : a.root) : pW (QuotientGroup.mk (v α)) = QuotientGroup.mk (w α) :=
    congrArg QuotientGroup.mk (Subtype.ext (hw α).symm)
  refine ⟨b, s, q, v, hb, ?_, fun _ ↦ rfl, ?_⟩
  · exact signedPermutationWeylEquiv_of_rootSetB_simple Q b₀ hroots b s hsimple
  · intro α; have h := hreflect α; change q (u (pW.symm (QuotientGroup.mk (w α)))) = _ at h
    rwa [← hProj α, pW.symm_apply_apply] at h
end OriginalCompactProduct
end Langlands.RealCoveringGroups
