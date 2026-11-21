import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinProductTableRows

/-! # Table 5 on the original covering compact subgroup -/

noncomputable section

open CategoryTheory Langlands.ClassicalAndExceptionalGroups LieAlgebra Matrix Module RealCoveringGroup Representation
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option Elab.async false

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ} {E₁ E₂ G E H : Type*}
  [Group E₁] [TopologicalSpace E₁] [IsTopologicalGroup E₁] [PathConnectedSpace E₁] [T2Space E₁]
  [Group E₂] [TopologicalSpace E₂] [IsTopologicalGroup E₂] [PathConnectedSpace E₂] [T2Space E₂]
  [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

local notation "J" => Fin (n+1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "Iₚ" => ModelWithCorners.prod Iₒ Iₒ
local notation "Q₊" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (1 : ℝ))
local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))

variable (C₁ : AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E₁)
  (h₁ : IsCoveringMap (C₁.proj : E₁ → Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ))
  (C₂ : AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E₂)
  (h₂ : IsCoveringMap (C₂.proj : E₂ → Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ))
  (C : AlgebraicDoubleCover G E) (A K : Subgroup G)

local notation "L" => C₁.preimage (specialLinearOrthogonalSubgroup J)
local notation "R" => C₂.preimage (specialLinearOrthogonalSubgroup J)
local notation "CL" => typeACompactOrthogonalCover C₁
local notation "CR" => typeACompactOrthogonalCover C₂
local notation "hL" => typeACompactOrthogonalCover_isCoveringMap C₁ h₁
local notation "hR" => typeACompactOrthogonalCover_isCoveringMap C₂ h₂
local notation "Iₖ" => 𝓘(ℝ, H)
local notation "K̃" => C.preimage K
local notation "M̃" => C.preimage (A ⊓ K)
local notation "Ã" => C.preimage A
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (Ã : Set E) : Subgroup E)
local notation "D̃" => Subgroup.subgroupOf Ã Ñ
local notation "iM" => Subgroup.inclusion (show M̃ ≤ K̃ from fun _ h ↦ h.2)
local notation "iN" => Subgroup.inclusion (inf_le_left : Ñ ≤ K̃)
local notation "Nₘ" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "N" => Subgroup.comap (MonoidHom.prodMap (AlgebraicDoubleCover.proj CL) (AlgebraicDoubleCover.proj CR)) Nₘ
local notation "w" => spinProductNormalizerWeylAction CL CR
local notation "D" => MonoidHom.ker w
local notation "Z" => typeDSpinPairedRootVectors CL CR hL hR
local notation "Γ" => typeDSpinPairedRotation CL CR hL hR
local notation "Dₘ" => MonoidHom.range (diagonalSignsToSpecialOrthogonal (ι := J))

private local instance : IsUniformAddGroup ↥S := (S).toAddSubgroup.isUniformAddGroup
private local instance : CompleteSpace ↥S := FiniteDimensional.complete ℝ _
private local instance : CompleteSpace H := FiniteDimensional.complete ℝ H
private local instance {K : Type*} [Group K] (X : FDRep ℂ K) : Module ℝ X := Module.restrictScalars ℝ ℂ X
private local instance {K : Type*} [Group K] (X : FDRep ℂ K) : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

variable [ChartedSpace H (C.preimage K)] [LieGroup 𝓘(ℝ, H) ∞ (C.preimage K)]
  [PathConnectedSpace (C₁.preimage (specialLinearOrthogonalSubgroup (Fin (n + 1))))]
  [PathConnectedSpace (C₂.preimage (specialLinearOrthogonalSubgroup (Fin (n + 1))))]
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (1 : ℝ))))]
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable (e : (C₁.preimage (specialLinearOrthogonalSubgroup (Fin (n + 1))) ×
      C₂.preimage (specialLinearOrthogonalSubgroup (Fin (n + 1)))) ≃ₜ* C.preimage K)
  (he : e ((typeACompactOrthogonalCover C₁).z, (typeACompactOrthogonalCover C₂).z) =
    (preimageCover C K).z)
  (f : G →* (Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) ℝ)ˣ)
  (hmem : ∀ g, g ∈ A ↔ Units.val (f g) ∈
    orthogonalSplitCartanMatrices (Function.Embedding.refl (Fin (n + 1))))
  (hdir : ∀ t : Fin (n + 1) → ℝ, ∃ g : A, (Units.val (f g.val)).toBlocks₁₂ =
    orthogonalProductSplitDiagonal (Function.Embedding.refl (Fin (n + 1))) t)
  (hK : ∀ g, Units.val (f (C.proj (e g).val)) =
    orthogonalProductBlockMatrix
      (((typeACompactOrthogonalCover C₁).proj.prodMap (typeACompactOrthogonalCover C₂).proj) g))

local notation "qN" => typeDSpinCoveredNormalizerEquiv C A K CL CR e.toMulEquiv f hmem hdir hK
local notation "qM" => typeDSpinCoveredCartanEquiv C A K CL CR e.toMulEquiv f hmem hdir hK
local notation "qW" => typeDSpinCoveredWeylEquiv C A K CL CR e.toMulEquiv f hmem hdir hK

set_option maxHeartbeats 2000000 in
private def typeDSpinActualRow {ι : Type*} (γ : ι → ℝ → K̃) (hγ₀ : ∀ α, γ α 0 = 1)
    (δ : FDRep ℂ M̃) (x : TypeDSpinTableFiveEntry n) : Prop := by
  let Z₀ (α : ι) : GroupLieAlgebra Iₖ K̃ := rootCompactGenerator (I := Iₖ) (γ α) (hγ₀ α)
  refine Exists (fun μ : FDRep ℂ K̃ ↦ Exists (fun μ₀ : Representation ℂ K̃ δ ↦ ?_))
  refine Exists (fun hm : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance μ.ρ ↦ ?_)
  refine Exists (fun hm₀ : IsSmoothFiniteRepresentation (I := Iₖ) inferInstance μ₀ ↦ ?_)
  refine And (Representation.IsIrreducible μ.ρ) (And ((preimageCover C K).IsGenuine μ.ρ) ?_)
  refine And (μ₀.comp iM = δ.ρ) (And ?_ (And ?_ (And ?_ ?_)))
  · exact HasRepresentationLevelAtMost (I := Iₖ) _ μ.ρ hm Z₀ (2 : ℝ)
  · exact HasRepresentationLevelAtMost (I := Iₖ) _ μ₀ hm₀ Z₀ (1 / 2 : ℝ)
  · exact TypeDSpinTableFiveShape CL hL CR hR e.toMulEquiv x μ inferInstance μ₀
  · exact Nonempty (Representation.Equiv
      (normalizerTensorRepresentation D̃ (μ₀.comp iN)
        ((typeDSpinWeylFDRep x.weylRow).ρ.comp (qW).toMonoidHom)) (μ.ρ.comp iN))

include he in
set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Each genuine Cartan class and each Weyl row is realized on the original
covering compact subgroup with its normalized rotations. -/
theorem exists_typeDSpinActualTableRow (hn : 2 ≤ n)
    (e₁ : L ≃ₜ* spinGroup Q₊) (e₂ : R ≃ₜ* spinGroup Q₋)
    (hz₁ : (e₁ (CL).z : CliffordAlgebra Q₊) = -1) (hz₂ : (e₂ (CR).z : CliffordAlgebra Q₋) = -1)
    (hx₁ : ∀ g, ((CL).proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q₊ (e₁ g) : Module.End ℝ (J → ℝ)))
    (hx₂ : ∀ g, ((CR).proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q₋ (e₂ g) : Module.End ℝ (J → ℝ)))
    {ι : Type*} (γ : ι → ℝ → K̃)
    (hγ : ∀ α : ι, ContMDiff 𝓘(ℝ, ℝ) Iₖ ∞ (γ α)) (hγ₀ : ∀ α : ι, γ α 0 = 1)
    (hcurves : ∀ α : ι, ∃ (u : U) (d c : ℝ), (d = 1 ∨ d = -1) ∧ (c = 1 ∨ c = -1) ∧
      ∀ t : ℝ, (e.symm (γ α t) : L × R) = Γ u d c t) :
    let Row := typeDSpinActualRow (H := H) C₁ h₁ C₂ h₂ C A K e f hmem hdir hK γ hγ₀
    (∀ (δ : FDRep ℂ M̃), Representation.IsIrreducible δ.ρ →
      (preimageCover C (A ⊓ K)).IsGenuine δ.ρ →
      ∀ row : TypeDSpinWeylRows n, ∃ (label : TypeASpinLabel n) (side : TypeDSpinFactor),
        Row δ ⟨side,label,row⟩) ∧
    (∀ x : TypeDSpinTableFiveEntry n, ∃ δ : FDRep ℂ M̃,
      Representation.IsIrreducible δ.ρ ∧ (preimageCover C (A ⊓ K)).IsGenuine δ.ρ ∧ Row δ x) := by
  letI := typeACoveredCompactChartedSpace CL hL
  letI := typeACoveredCompactChartedSpace CR hR
  letI := typeACoveredCompactLieGroup CL hL
  letI := typeACoveredCompactLieGroup CR hR
  intro Row
  let Z₀ := fun α ↦ rootCompactGenerator (I := Iₖ) (γ α) (hγ₀ α)
  let m : M̃ ≃* D := qM
  let z := (spinProductNormalizerCartanEquiv CL CR).symm (DoubleCoverDifference.diagonalInvolution
    (preimageCover CL Dₘ) (preimageCover CR Dₘ))
  have hProduct := exists_typeDSpinProductTableRow C₁ h₁ C₂ h₂ hn e₁ e₂ hz₁ hz₂ hx₁ hx₂
  rcases hProduct with ⟨hAll, hTable⟩
  have hz : m ((preimageCover C (A ⊓ K)).z) = z := by
    apply Subtype.ext
    apply Subtype.ext
    change e.symm ((preimageCover C K).z) = ((CL).z, (CR).z)
    rw [← he, e.symm_apply_apply]
  have transport (δ : FDRep ℂ M̃) (x : TypeDSpinTableFiveEntry n)
      (ν : FDRep ℂ (L × R)) (ν₀ : Representation ℂ (L × R) δ)
      (hnν : IsSmoothFiniteRepresentation (K := L × R) (W := ν) (I := Iₚ) inferInstance ν.ρ)
      (hn₀ : IsSmoothFiniteRepresentation (K := L × R) (W := δ) (I := Iₚ) inferInstance ν₀)
      (hνi : Representation.IsIrreducible ν.ρ) (hνg : ∀ v, ν.ρ ((CL).z,(CR).z) v = -v)
      (hres : ((ν₀.comp (N).subtype).comp (D).subtype) = δ.ρ.comp m.symm.toMonoidHom)
      (hlev : HasRepresentationLevelAtMost (K := L × R) (V := ν) (I := Iₚ) _ ν.ρ hnν Z (2 : ℝ))
      (hlev₀ : HasRepresentationLevelAtMost (K := L × R) (V := δ) (I := Iₚ) _ ν₀ hn₀ Z (1 / 2 : ℝ))
      (hshape : TypeDSpinTableFiveShape CL hL CR hR (MulEquiv.refl (L × R)) x ν inferInstance ν₀)
      (T : Representation.Equiv
        (normalizerTensorRepresentation D (ν₀.comp (N).subtype)
          ((typeDSpinWeylFDRep x.weylRow).ρ.comp (QuotientGroup.kerLift w))) (ν.ρ.comp (N).subtype)) :
      Row δ x := by
    change typeDSpinActualRow (H := H) C₁ h₁ C₂ h₂ C A K e f hmem hdir hK γ hγ₀ δ x
    unfold typeDSpinActualRow
    let b := e.symm.toMulEquiv.toMonoidHom
    have hb : ContMDiff Iₖ Iₚ ∞ b := TauCeti.Lie.contMDiff_of_continuous_monoidHom b e.symm.continuous
    let μ := ν.ρ.comp b
    let μ₀ := ν₀.comp b
    have hs {F : Type} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
        (hF : Module.Finite ℂ F) (ρ : Representation ℂ (L × R) F)
        (hsρ : IsSmoothFiniteRepresentation (I := Iₚ) hF ρ) (c : ℝ)
        (hl : HasRepresentationLevelAtMost (I := Iₚ) hF ρ hsρ Z c) :
        HasRepresentationLevelAtMost (I := Iₖ) hF (ρ.comp b) (hsρ.comp b hb) Z₀ c := by
      apply hasRepresentationLevelAtMost_of_compactComparison b hb γ
        (fun x : U × ({s : ℝ // s = 1 ∨ s = -1} × {s : ℝ // s = 1 ∨ s = -1}) ↦
          Γ x.1 x.2.1.val x.2.2.val) hγ
        (fun x ↦ contMDiff_typeDSpinPairedRotation CL CR hL hR x.1 x.2.1.val x.2.2.val) hγ₀
        (fun _ ↦ typeDSpinPairedRotation_zero CL CR hL hR _ _ _) _ hF ρ hsρ c hl
      intro α
      obtain ⟨u,d,c,hd,hc,h⟩ := hcurves α
      exact ⟨⟨u,⟨d,hd⟩,⟨c,hc⟩⟩, h⟩
    have hδ : μ₀.comp iM = δ.ρ := by
      apply MonoidHom.ext
      intro g
      apply LinearMap.ext
      intro v
      have h := DFunLike.congr_fun (DFunLike.congr_fun hres (m g)) v
      change ν₀ (b (iM g)) v = δ.ρ g v
      change ν₀ (m g).val.val v = δ.ρ (m.symm (m g)) v at h
      exact h.trans (congrArg (fun y : M̃ ↦ δ.ρ y v) (m.symm_apply_apply g))
    have hgμ : (preimageCover C K).IsGenuine μ := by
      intro v
      change ν.ρ (e.symm ((preimageCover C K).z)) v = -v
      rw [← he, e.symm_apply_apply]
      exact hνg v
    let T₀ := normalizerTensorEquiv_of_compactComparison D̃ D iN (N).subtype b (qN).toMonoidHom rfl
      (qW).toMonoidHom (QuotientGroup.kerLift w)
      (typeDSpinCoveredWeylEquiv_mk C A K CL CR e.toMulEquiv f hmem hdir hK)
      ν₀ ν.ρ (typeDSpinWeylFDRep x.weylRow).ρ T
    refine ⟨FDRep.of μ, μ₀, hnν.comp b hb, hn₀.comp b hb,
      (irreducible_comp_surjective_iff b e.symm.surjective _).mpr hνi,
      hgμ, hδ, hs _ ν.ρ hnν 2 hlev, hs _ ν₀ hn₀ (1 / 2) hlev₀, ?_, ⟨T₀⟩⟩
    have hbe : b.comp e.toMulEquiv.toMonoidHom = MonoidHom.id _ := by
      apply MonoidHom.ext
      intro g
      exact e.symm_apply_apply g
    have hbs : b.comp ((MulEquiv.prodComm : R × L ≃* L × R).trans e.toMulEquiv).toMonoidHom =
        (MulEquiv.prodComm : R × L ≃* L × R).toMonoidHom := by
      apply MonoidHom.ext
      intro g
      exact e.symm_apply_apply ((MulEquiv.prodComm : R × L ≃* L × R) g)
    rcases x with ⟨side,label,row⟩
    cases side
    · have hswap : ((MulEquiv.prodComm : R × L ≃* L × R).trans
          (MulEquiv.refl (L × R))).toMonoidHom =
          (MulEquiv.prodComm : R × L ≃* L × R).toMonoidHom := rfl
      simpa only [TypeDSpinTableFiveShape, FDRep.of_ρ', μ, μ₀, hswap,
        MonoidHom.comp_assoc, hbs] using hshape
    · have hrefl : (MulEquiv.refl (L × R)).toMonoidHom = MonoidHom.id (L × R) := rfl
      simpa only [TypeDSpinTableFiveShape, FDRep.of_ρ', μ, μ₀, hrefl,
        MonoidHom.comp_assoc, hbe, MonoidHom.comp_id] using hshape
  constructor
  · intro δ hi hg row
    let δ' := FDRep.of (δ.ρ.comp m.symm.toMonoidHom)
    have hi' : Representation.IsIrreducible δ'.ρ :=
      (irreducible_comp_surjective_iff m.symm.toMonoidHom m.symm.surjective _).mpr hi
    have hg' : δ'.ρ z = -1 := by
      apply LinearMap.ext
      intro v
      change δ.ρ (m.symm z) v = -v
      rw [← hz, m.symm_apply_apply]
      exact hg v
    obtain ⟨label,side,ν,ν₀,hnν,hn₀,hνi,hνg,hres,hlev,hlev₀,hshape,⟨T⟩⟩ := hAll δ' hi' hg' row
    exact ⟨label, side, transport δ ⟨side,label,row⟩ ν ν₀ hnν hn₀ hνi hνg hres hlev hlev₀ hshape T⟩
  · intro x
    obtain ⟨δ',hi',hg',ν,ν₀,hnν,hn₀,hνi,hνg,hres,hlev,hlev₀,hshape,⟨T⟩⟩ := hTable x
    let δ := FDRep.of (δ'.ρ.comp m.toMonoidHom)
    have hi : Representation.IsIrreducible δ.ρ :=
      (irreducible_comp_surjective_iff m.toMonoidHom m.surjective _).mpr hi'
    have hg : (preimageCover C (A ⊓ K)).IsGenuine δ.ρ := by
      intro v
      change δ'.ρ (m ((preimageCover C (A ⊓ K)).z)) v = -v
      rw [hz, hg', LinearMap.neg_apply, Module.End.one_apply]
    have hcomp : δ'.ρ = δ.ρ.comp m.symm.toMonoidHom := by
      apply MonoidHom.ext
      intro g
      exact congrArg (fun y : D ↦ δ'.ρ y) (m.apply_symm_apply g).symm
    exact ⟨δ, hi, hg, transport δ x ν ν₀ hnν hn₀ hνi hνg
      (hres.trans hcomp) hlev hlev₀ hshape T⟩

end Langlands.RealCoveringGroups
