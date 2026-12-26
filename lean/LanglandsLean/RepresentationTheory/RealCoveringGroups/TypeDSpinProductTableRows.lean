import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinRightRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinCoveredNormalizer

/-! # Both inducing factors in the compact spin product -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open CategoryTheory RealCoveringGroup Representation
open scoped ContDiff Manifold TensorProduct
variable {J G E L K : Type*} {N N' W V F X : Type*}
  [Group G] [Group E] [Group L] [Group K] [Group N] [Group N'] [Group W]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F] [AddCommGroup X] [Module ℂ X]

set_option backward.isDefEq.respectTransparency false in
/-- A compact comparison and its normalizer comparison transport the
tensor description of a row, preserving the actual Weyl action. -/
def normalizerTensorEquiv_of_compactComparison
    (D : Subgroup N) [D.Normal] (D' : Subgroup N') [D'.Normal]
    (i : N →* K) (i' : N' →* L) (e : K →* L) (n : N →* N')
    (hi : e.comp i = i'.comp n)
    (w : N ⧸ D →* W) (w' : N' ⧸ D' →* W)
    (hw : ∀ g : N, w (QuotientGroup.mk g) = w' (QuotientGroup.mk (n g)))
    (μ₀ : Representation ℂ L F) (μ : Representation ℂ L V) (σ : Representation ℂ W X)
    (T : Representation.Equiv (normalizerTensorRepresentation D' (μ₀.comp i') (σ.comp w')) (μ.comp i')) :
    Representation.Equiv (normalizerTensorRepresentation D ((μ₀.comp e).comp i) (σ.comp w))
      ((μ.comp e).comp i) := by
  refine Representation.Equiv.mk T.toLinearEquiv fun g ↦ ?_
  have h := T.isIntertwining' (n g)
  have he : e (i g) = i' (n g) := DFunLike.congr_fun hi g
  have hwg : w (QuotientGroup.mk' D g) = w' (QuotientGroup.mk' D' (n g)) := hw g
  simpa only [normalizerTensorRepresentation, Representation.tprod_apply,
    MonoidHom.comp_apply, he, hwg] using h

section Rotation

variable {A H A' H' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ A H} {I' : ModelWithCorners ℝ A' H'}
  [TopologicalSpace K] [ChartedSpace H K] [TopologicalSpace L] [ChartedSpace H' L]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A compact isomorphism transports a level bound when each prescribed
curve corresponds to one of the comparison curves. -/
theorem hasRepresentationLevelAtMost_of_compactComparison
    {ι κ : Type*} (e : K →* L) (he : ContMDiff I I' ∞ e)
    (γ : ι → ℝ → K) (γ' : κ → ℝ → L)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (γ' i))
    (h₀ : ∀ i, γ i 0 = 1) (h₀' : ∀ i, γ' i 0 = 1)
    (hγ : ∀ i, ∃ j, ∀ t, e (γ i t) = γ' j t)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ L V)
    (hμ : IsSmoothFiniteRepresentation (I := I') hV μ) (c : ℝ)
    (h : HasRepresentationLevelAtMost (I := I') hV μ hμ
      (fun i ↦ rootCompactGenerator (I := I') (γ' i) (h₀' i)) c) :
    HasRepresentationLevelAtMost (I := I) hV (μ.comp e) (hμ.comp e he)
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (h₀ i)) c := by
  choose f hf using hγ
  exact hasRepresentationLevelAtMost_comp_of_restricted_rotations (I := I') (I' := I) hV μ hμ e he
    f γ' γ hs' hs h₀' h₀ hf c h

end Rotation
end
open CategoryTheory Langlands.ClassicalAndExceptionalGroups LieAlgebra Matrix Module RealCoveringGroup Representation
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option Elab.async false

variable {n : ℕ} {E₁ E₂ : Type*}
  [Group E₁] [TopologicalSpace E₁] [IsTopologicalGroup E₁] [PathConnectedSpace E₁] [T2Space E₁]
  [Group E₂] [TopologicalSpace E₂] [IsTopologicalGroup E₂] [PathConnectedSpace E₂] [T2Space E₂]

local notation "J" => Fin (n+1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "M" => specialLinearDiagonalCartan J ⊓ specialLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "Iₚ" => ModelWithCorners.prod Iₒ Iₒ
local notation "Dₘ" => MonoidHom.range (diagonalSignsToSpecialOrthogonal (ι := J))
local notation "Q₊" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (1 : ℝ))
local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))

variable (C₁ : AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E₁)
  (h₁ : IsCoveringMap (C₁.proj : E₁ → Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ))
  (C₂ : AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E₂)
  (h₂ : IsCoveringMap (C₂.proj : E₂ → Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ))

local notation "L" => C₁.preimage (specialLinearOrthogonalSubgroup J)
local notation "R" => C₂.preimage (specialLinearOrthogonalSubgroup J)
local notation "CL" => typeACompactOrthogonalCover C₁
local notation "CR" => typeACompactOrthogonalCover C₂
local notation "hL" => typeACompactOrthogonalCover_isCoveringMap C₁ h₁
local notation "hR" => typeACompactOrthogonalCover_isCoveringMap C₂ h₂
local notation "Nₘ" => orthogonalProductSplitNormalizer (Function.Embedding.refl J)
local notation "N" => Subgroup.comap (MonoidHom.prodMap (AlgebraicDoubleCover.proj CL) (AlgebraicDoubleCover.proj CR)) Nₘ
local notation "N'" => Subgroup.comap (MonoidHom.prodMap (AlgebraicDoubleCover.proj CR) (AlgebraicDoubleCover.proj CL)) Nₘ
local notation "w" => spinProductNormalizerWeylAction CL CR
local notation "w'" => spinProductNormalizerWeylAction CR CL
local notation "D" => MonoidHom.ker w
local notation "D'" => MonoidHom.ker w'
local notation "Z" => typeDSpinPairedRootVectors CL CR hL hR
local notation "Z'" => typeDSpinPairedRootVectors CR CL hR hL
local notation "dL" => typeDSpinRightCartanProjection C₁ CR
local notation "dR" => typeDSpinRightCartanProjection C₂ CL
local notation "eN" => spinProductNormalizerSwap CL CR
local notation "eD" => spinProductNormalizerCartanSwap CL CR
local notation "e₀" => spinProductNormalizerCartanEquiv CL CR

private local instance (F : Type*) [AddCommGroup F] [Module ℂ F] : Module ℝ F :=
  Module.restrictScalars ℝ ℂ F
private local instance (F : Type*) [AddCommGroup F] [Module ℂ F] : IsScalarTower ℝ ℂ F :=
  IsScalarTower.restrictScalars ℝ ℂ F

variable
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

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2000000 in
/-- Each genuine split Cartan type and each table Weyl row have a smooth
genuine petite representative on the compact spin product. Factor
exchange preserves the normalizer tensor and the level. -/
theorem exists_typeDSpinProductTableRow (hn : 2 ≤ n)
    (e₁ : L ≃ₜ* spinGroup Q₊) (e₂ : R ≃ₜ* spinGroup Q₋)
    (hz₁ : (e₁ (CL).z : CliffordAlgebra Q₊) = -1) (hz₂ : (e₂ (CR).z : CliffordAlgebra Q₋) = -1)
    (hx₁ : ∀ g, ((CL).proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q₊ (e₁ g) : Module.End ℝ (J → ℝ)))
    (hx₂ : ∀ g, ((CR).proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q₋ (e₂ g) : Module.End ℝ (J → ℝ))) :
    letI := typeACoveredCompactChartedSpace CL hL
    letI := typeACoveredCompactChartedSpace CR hR
    letI := typeACoveredCompactLieGroup CL hL
    letI := typeACoveredCompactLieGroup CR hR
    let z := (e₀).symm (DoubleCoverDifference.diagonalInvolution
      (preimageCover CL Dₘ) (preimageCover CR Dₘ))
    let Row (δ : FDRep ℂ D) (x : TypeDSpinTableFiveEntry n) :=
      ∃ (μ : FDRep ℂ (L × R)) (μ₀ : Representation ℂ (L × R) δ)
        (hm : IsSmoothFiniteRepresentation (K := L × R) (W := μ)
          (I := Iₚ) inferInstance μ.ρ)
        (hm₀ : IsSmoothFiniteRepresentation (K := L × R) (W := δ)
          (I := Iₚ) inferInstance μ₀),
      IsIrreducible μ.ρ ∧ (∀ v, μ.ρ ((CL).z, (CR).z) v = -v) ∧
      ((μ₀.comp (N).subtype).comp (D).subtype) = δ.ρ ∧
      HasRepresentationLevelAtMost (K := L × R) (V := μ) (I := Iₚ)
        _ μ.ρ hm Z (by exact (2 : ℝ)) ∧
      HasRepresentationLevelAtMost (K := L × R) (V := δ) (I := Iₚ)
        _ μ₀ hm₀ Z (by exact (1 / 2 : ℝ)) ∧
      TypeDSpinTableFiveShape CL hL CR hR (MulEquiv.refl (L × R)) x μ inferInstance μ₀ ∧
      Nonempty (Representation.Equiv
        (normalizerTensorRepresentation D (μ₀.comp (N).subtype)
          ((typeDSpinWeylFDRep x.weylRow).ρ.comp (QuotientGroup.kerLift w))) (μ.ρ.comp (N).subtype))
    (∀ (δ : FDRep ℂ D), IsIrreducible δ.ρ → δ.ρ z = -1 →
      ∀ row : TypeDSpinWeylRows n, ∃ label side, Row δ ⟨side,label,row⟩) ∧
    (∀ x : TypeDSpinTableFiveEntry n, ∃ δ : FDRep ℂ D,
      IsIrreducible δ.ρ ∧ δ.ρ z = -1 ∧ Row δ x) := by
  letI := typeACoveredCompactChartedSpace CL hL
  letI := typeACoveredCompactChartedSpace CR hR
  letI := typeACoveredCompactLieGroup CL hL
  letI := typeACoveredCompactLieGroup CR hR
  intro z Row
  letI : Finite D := finite_spinProductNormalizerCartan CL CR
  letI : Finite D' := finite_spinProductNormalizerCartan CR CL
  have hLeft :=
    exists_typeDSpinRightTableFiveRows CR hR C₁ h₁ 1 hn (Or.inl rfl) e₁ hz₁ hx₁
  rcases hLeft with ⟨labelL, HL⟩
  have hRight :=
    exists_typeDSpinRightTableFiveRows CL hL C₂ h₂ (-1) hn (Or.inr rfl) e₂ hz₂ hx₂
  rcases hRight with ⟨labelR, HR⟩
  let pL := (dL).comp (eD).toMonoidHom
  have leftRows (δ : FDRep ℂ D)
      (δ₁ : Representation ℂ (C₁.preimage M) δ) (hi₁ : IsIrreducible δ₁)
      (hg₁ : (preimageCover C₁ M).IsGenuine δ₁) (hδ : δ₁.comp pL = δ.ρ)
      (row : TypeDSpinWeylRows n) :
      Row δ ⟨.left, labelL (Quotient.mk _ ⟨FDRep.of (V := δ) δ₁,hi₁,hg₁⟩), row⟩ := by
    have hLeftRow := HL (FDRep.of (V := δ) δ₁)
      (by simpa only [FDRep.of_ρ'] using hi₁) (by simpa only [FDRep.of_ρ'] using hg₁) row
    simp only [FDRep.of_ρ'] at hLeftRow
    rcases hLeftRow with ⟨ν, ν₀, hnν, hn₀, hνi, hνg, hres, hlev, hlev₀, hshape, ⟨T⟩⟩
    let c := (MulEquiv.prodComm : L × R ≃* R × L).toMonoidHom
    have hcs : ContMDiff Iₚ Iₚ ∞ c := contMDiff_snd.prodMk contMDiff_fst
    let μ : Representation ℂ (L × R) ν := ν.ρ.comp c
    let μ₀ : Representation ℂ (L × R) δ := ν₀.comp c
    have hRes : ((μ₀.comp (N).subtype).comp (D).subtype) = δ.ρ := by
      apply MonoidHom.ext
      intro g
      apply LinearMap.ext
      intro v
      have hh := DFunLike.congr_fun (DFunLike.congr_fun hres (eD g)) v
      change ν₀ (eD g).val.val v = δ₁ (dL (eD g)) v at hh
      change ν₀ (c g.val.val) v = δ.ρ g v
      rw [show c g.val.val = (eD g).val.val from rfl, hh]
      exact DFunLike.congr_fun (DFunLike.congr_fun hδ g) v
    let Γ := typeDSpinPairedRotation CL CR hL hR
    let Γ' := typeDSpinPairedRotation CR CL hR hL
    let f := fun x : U × ({s : ℝ // s = 1 ∨ s = -1} × {s : ℝ // s = 1 ∨ s = -1}) ↦
      (x.1, x.2.2, x.2.1)
    have hbounds {F : Type} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
        (h : Module.Finite ℂ F) (ρ : Representation ℂ (R × L) F)
        (hs : IsSmoothFiniteRepresentation (K := R × L) (W := F) (I := Iₚ) h ρ) (d : ℝ)
        (hl : HasRepresentationLevelAtMost (K := R × L) (V := F) (I := Iₚ) h ρ hs Z' d) :
        HasRepresentationLevelAtMost (K := L × R) (V := F) (I := Iₚ)
          h (ρ.comp c) (hs.comp c hcs) Z d :=
      hasRepresentationLevelAtMost_comp_of_restricted_rotations (I := Iₚ) (I' := Iₚ) h ρ hs c hcs f
        (fun j ↦ Γ' j.1 j.2.1.val j.2.2.val) (fun j ↦ Γ j.1 j.2.1.val j.2.2.val)
        (fun j ↦ contMDiff_typeDSpinPairedRotation CR CL hR hL _ _ _)
        (fun j ↦ contMDiff_typeDSpinPairedRotation CL CR hL hR _ _ _)
        (fun _ ↦ typeDSpinPairedRotation_zero CR CL hR hL _ _ _)
        (fun _ ↦ typeDSpinPairedRotation_zero CL CR hL hR _ _ _) (fun _ _ ↦ rfl) d hl
    let T' := normalizerTensorEquiv_of_compactComparison D D' (N).subtype (N').subtype c (eN).toMonoidHom rfl
      (QuotientGroup.kerLift w) (QuotientGroup.kerLift w')
      (fun g ↦ (spinProductNormalizerSwap_weyl CL CR g).symm) ν₀ ν.ρ (typeDSpinWeylFDRep row).ρ T
    refine ⟨FDRep.of (V := ν) μ, μ₀, ?_⟩
    simp only [FDRep.of_ρ']
    refine ⟨hnν.comp c hcs, hn₀.comp c hcs,
      (irreducible_comp_surjective_iff c
        (MulEquiv.prodComm : L × R ≃* R × L).surjective ν.ρ).mpr hνi,
      hνg, hRes, hbounds _ ν.ρ hnν 2 hlev, hbounds _ ν₀ hn₀ (1 / 2) hlev₀, ?_, ⟨T'⟩⟩
    have hf : c.comp ((MulEquiv.prodComm : R × L ≃* L × R).toMonoidHom) =
        MonoidHom.id _ := by ext g <;> rfl
    have hswap : ((MulEquiv.prodComm : R × L ≃* L × R).trans
        (MulEquiv.refl (L × R))).toMonoidHom =
        (MulEquiv.prodComm : R × L ≃* L × R).toMonoidHom := rfl
    simp only [TypeDSpinTableFiveShape, hswap, FDRep.of_ρ', μ, μ₀,
      MonoidHom.comp_assoc, hf, MonoidHom.comp_id,
      TypeDSpinTableFiveRightShape, typeDSpinTableFiveOrdinaryFactor,
      TypeDSpinTableFiveEntry.spinDoubledHighestWeight, TypeDSpinTableFiveEntry.spinLastNegative,
      TypeDSpinTableFiveEntry.exteriorLastNegative] at hshape ⊢
    set_option backward.isDefEq.respectTransparency false in
      exact hshape
  have rightRows (δ : FDRep ℂ D)
      (δ₂ : Representation ℂ (C₂.preimage M) δ) (hi₂ : IsIrreducible δ₂)
      (hg₂ : (preimageCover C₂ M).IsGenuine δ₂) (hδ : δ₂.comp dR = δ.ρ)
      (row : TypeDSpinWeylRows n) :
      Row δ ⟨.right, labelR (Quotient.mk _ ⟨FDRep.of (V := δ) δ₂,hi₂,hg₂⟩), row⟩ := by
    have hRightRow := HR (FDRep.of (V := δ) δ₂)
      (by simpa only [FDRep.of_ρ'] using hi₂) (by simpa only [FDRep.of_ρ'] using hg₂) row
    simp only [FDRep.of_ρ'] at hRightRow
    rcases hRightRow with ⟨ν, ν₀, hnν, hn₀, hνi, hνg, hres, hlev, hlev₀, hshape, ⟨T⟩⟩
    exact ⟨ν, ν₀, hnν, hn₀, hνi, hνg, hres.trans hδ, hlev, hlev₀, hshape, ⟨T⟩⟩
  constructor
  · intro δ hi hg row
    rcases spinProductNormalizerCartan_genuine_factor CL CR δ.ρ hi hg with
      ⟨α, hα, hαg, hδ⟩ | ⟨α, hα, hαg, hδ⟩
    · let a := typeACoveredCartanOrthogonalEquiv C₁
      let δ₁ : Representation ℂ (C₁.preimage M) δ := α.comp a.toMonoidHom
      have hδ₁i : IsIrreducible δ₁ := (irreducible_comp_surjective_iff _ a.surjective α).mpr hα
      have hδ₁g : (preimageCover C₁ M).IsGenuine δ₁ := hαg
      have hEq : δ₁.comp pL = δ.ρ := by
        ext g v
        have hproj : a (pL g) = spinCartanFst _ _ (e₀ g) := by
          apply Subtype.ext
          rfl
        change α (a (pL g)) v = δ.ρ g v
        calc
          α (a (pL g)) v = α (spinCartanFst _ _ (e₀ g)) v :=
            congrArg (fun y ↦ α y v) hproj
          _ = δ.ρ g v := DFunLike.congr_fun (DFunLike.congr_fun hδ g) v
      exact ⟨_, .left, leftRows δ δ₁ hδ₁i hδ₁g hEq row⟩
    · let a := typeACoveredCartanOrthogonalEquiv C₂
      let δ₂ : Representation ℂ (C₂.preimage M) δ := α.comp a.toMonoidHom
      have hδ₂i : IsIrreducible δ₂ := (irreducible_comp_surjective_iff _ a.surjective α).mpr hα
      have hδ₂g : (preimageCover C₂ M).IsGenuine δ₂ := hαg
      have hEq : δ₂.comp dR = δ.ρ := by
        ext g v
        have hproj : a (dR g) = spinCartanSnd _ _ (e₀ g) := by
          dsimp only [a, typeDSpinRightCartanProjection, MonoidHom.comp_apply]
          exact a.apply_symm_apply _
        change α (a (dR g)) v = δ.ρ g v
        calc
          α (a (dR g)) v = α (spinCartanSnd _ _ (e₀ g)) v :=
            congrArg (fun y ↦ α y v) hproj
          _ = δ.ρ g v := DFunLike.congr_fun (DFunLike.congr_fun hδ g) v
      exact ⟨_, .right, rightRows δ δ₂ hδ₂i hδ₂g hEq row⟩
  · rintro ⟨side,label,row⟩
    cases side
    · have hRepresentative := Quotient.exists_rep (labelL.symm label)
      rcases hRepresentative with ⟨δ₁, hδ₁⟩
      have hlabel : labelL (Quotient.mk _ δ₁) = label := by
        rw [hδ₁, labelL.apply_symm_apply]
      let δ : FDRep ℂ D := FDRep.of (V := δ₁.obj) (δ₁.obj.ρ.comp pL)
      have hpL : Function.Surjective pL :=
        (typeDSpinRightCartanProjection_surjective C₁ CR).comp (eD).surjective
      have hi : IsIrreducible δ.ρ :=
        (irreducible_comp_surjective_iff pL hpL _).mpr δ₁.property.1
      have hg : δ.ρ z = -1 := by
        apply LinearMap.ext
        intro v
        change δ₁.obj.ρ (preimageCover C₁ M).z v = -v
        exact δ₁.property.2 v
      refine ⟨δ, hi, hg, ?_⟩
      have h := leftRows δ δ₁.obj.ρ δ₁.property.1 δ₁.property.2 rfl row
      exact (congrArg (fun l ↦ Row δ ⟨.left, l, row⟩) hlabel).mp h
    · have hRepresentative := Quotient.exists_rep (labelR.symm label)
      rcases hRepresentative with ⟨δ₂, hδ₂⟩
      have hlabel : labelR (Quotient.mk _ δ₂) = label := by
        rw [hδ₂, labelR.apply_symm_apply]
      let δ : FDRep ℂ D := FDRep.of (V := δ₂.obj) (δ₂.obj.ρ.comp dR)
      have hi : IsIrreducible δ.ρ :=
        (irreducible_comp_surjective_iff dR (typeDSpinRightCartanProjection_surjective C₂ CL) _).mpr
          δ₂.property.1
      have hg : δ.ρ z = -1 := by
        apply LinearMap.ext
        intro v
        change δ₂.obj.ρ (preimageCover C₂ M).z v = -v
        exact δ₂.property.2 v
      refine ⟨δ, hi, hg, ?_⟩
      have h := rightRows δ δ₂.obj.ρ δ₂.property.1 δ₂.property.2 rfl row
      exact (congrArg (fun l ↦ Row δ ⟨.right, l, row⟩) hlabel).mp h

end Langlands.RealCoveringGroups
