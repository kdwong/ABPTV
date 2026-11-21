import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordCompactRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordVolumeRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDSpinSingleFactorRows

/-! # The inducing and target spin actions in the exterior rows -/

noncomputable section

open CategoryTheory Langlands.ClassicalAndExceptionalGroups CliffordAlgebra LieAlgebra Matrix Module
  RealCoveringGroup Representation
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option Elab.async false

private local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ} {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E]

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "M" => A ⊓ K
local notation "D" => MonoidHom.range (diagonalSignsToSpecialOrthogonal (ι := J))
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
private local instance : IsUniformAddGroup ↥S := (S).toAddSubgroup.isUniformAddGroup
private local instance : CompleteSpace ↥S := FiniteDimensional.complete ℝ ↥S
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (C : AlgebraicDoubleCover (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) E)
  (hp : IsCoveringMap (C.proj : E → Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)) (s : ℝ)
local notation "Kc" => C.preimage K
local notation "Mc" => C.preimage M
local notation "Cc" => preimageCover C M
local notation "Co" => typeACompactOrthogonalCover C
local notation "ho" => typeACompactOrthogonalCover_isCoveringMap C hp
local notation "γ" => typeACoveredCompactPlaneRotation Co ho
local notation "h₀" => typeACoveredCompactPlaneRotation_zero Co ho
local notation "Z" => fun e : U ↦ rootCompactGenerator (I := Iₒ) (γ e) (h₀ e)
local notation "iM" => Subgroup.inclusion (show Mc ≤ Kc from fun _ h ↦ h.2)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)
local notation "Cl" => CliffordAlgebra Q
local notation "Cl₀" => CliffordAlgebra.even Q

private local instance (δ : FDRep ℂ Mc) : Module ℝ δ := Module.restrictScalars ℝ ℂ δ
private local instance (δ : FDRep ℂ Mc) : IsScalarTower ℝ ℂ δ := IsScalarTower.restrictScalars ℝ ℂ δ

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s)))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s)))]
  (e : C.preimage (specialLinearOrthogonalSubgroup (Fin (n + 1))) ≃ₜ*
    spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s)))
  (hz : (e (typeACompactOrthogonalCover C).z :
    CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s))) = -1)
  (hx : ∀ g, ((typeACompactOrthogonalCover C).proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s))
      (e g) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hz hx in
set_option backward.isDefEq.respectTransparency false in
/-- The genuine finite Cartan action extends to a smooth spin action;
its volume character is recovered from the consecutive half turns. -/
theorem exists_typeDSpinExteriorInducingAction (hs : s = 1 ∨ s = -1)
    (δ : FDRep ℂ Mc) (hi : IsIrreducible δ.ρ) (hg : (Cc).IsGenuine δ.ρ)
    (f : Fin r → U)
    (hf₀ : ∀ i, f i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (hf₁ : ∀ i, f i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (b : TypeASpinLabel n) (c : Even (n + 1) → Mc)
    (hc : ∀ H, iM (c H) = ((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (f i) Real.pi)).prod)
    (hχ : ∀ H v, δ.ρ (c H) v = ((-Complex.I) ^ r * (if b.val then -1 else 1)) • v) :
    letI := typeACoveredCompactChartedSpace Co ho
    letI := typeACoveredCompactLieGroup Co ho
    ∃ ρ : Cl₀ →ₐ[ℝ] Module.End ℂ δ,
      let μ₀ := evenCliffordCompactRepresentation s e ρ
      μ₀.comp iM = δ.ρ ∧ (Co).IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
      (∃ hμ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance μ₀,
        HasRepresentationLevelAtMost (I := Iₒ) inferInstance μ₀ hμ Z (1 / 2)) ∧
      ∀ H : Even (n + 1),
        ρ (spinCliffordVolume s (by simpa using H)) = ((s : ℂ) ^ r * (-Complex.I) ^ r *
          (if b.val then -1 else 1)) • (1 : Module.End ℂ δ) := by
  letI := typeACoveredCompactChartedSpace Co ho
  letI := typeACoveredCompactLieGroup Co ho
  let q := typeACoveredCartanOrthogonalEquiv C
  let δ' := δ.ρ.comp q.symm.toMonoidHom
  have hδ' : (preimageCover Co D).IsGenuine δ' := hg
  obtain ⟨ρ, hρ, -⟩ := existsUnique_spinCartanCliffordAction s Co e.toMulEquiv hz hx hs δ' hδ'
  let μ := evenCliffordCompactRepresentation s e ρ
  have hres : μ.comp iM = δ.ρ := by
    ext g v
    change μ (iM g) v = δ.ρ g v
    have h := LinearMap.congr_fun (hρ (q g)) v
    change μ (iM g) v = δ.ρ (q.symm (q g)) v at h
    simpa only [q.symm_apply_apply] using h
  have hgen : (Co).IsGenuine μ := by
    intro v
    change μ (iM (Cc).z) v = -v
    rw [← show (μ.comp iM) (Cc).z = μ (iM (Cc).z) from rfl, hres]
    exact hg v
  have hirr : IsIrreducible μ := by
    letI : IsIrreducible (μ.comp iM) := hres.symm ▸ hi
    exact isIrreducible_of_restriction μ iM
  let hμ := isSmoothFiniteRepresentation_evenCliffordCompact s Co ho e ρ
  refine ⟨ρ, hres, hgen, hirr, ⟨hμ, hasRepresentationLevelAtMost_evenCliffordCompact
    s Co ho e ρ hs hx hμ⟩, fun H ↦ ?_⟩
  apply spinCliffordVolume_character_of_halfRotations s hs Co ho e hx f hf₀ hf₁ H
  apply LinearMap.ext
  intro v
  change μ (((Finset.univ : Finset (Fin r)).toList.map (fun i ↦ γ (f i) Real.pi)).prod) v = _
  rw [← hc H, ← show (μ.comp iM) (c H) v = μ (iM (c H)) v from rfl, hres]
  exact hχ H v

include hz hx in
set_option backward.isDefEq.respectTransparency false in
/-- The even Clifford action of degree at most one-half has the spin
highest weight specified by the volume character. -/
theorem hasPairedCompactHighestWeight_evenCliffordCompact
    (hn : 2 ≤ n) (hs : s = 1 ∨ s = -1)
    (δ : FDRep ℂ Mc) [Nontrivial δ] (ρ : Cl₀ →ₐ[ℝ] Module.End ℂ δ)
    (hgen : (Co).IsGenuine (evenCliffordCompactRepresentation s e ρ))
    (b : TypeASpinLabel n)
    (hvol : ∀ H : Even (n + 1),
      ρ (spinCliffordVolume s (by simpa using H)) =
        ((s : ℂ) ^ r * (-Complex.I) ^ r * (if b.val then -1 else 1)) • (1 : Module.End ℂ δ))
    (f : Fin r → U)
    (hf₀ : ∀ i, f i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (hf₁ : ∀ i, f i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (opp : J → J) (ho' : Function.Involutive opp) (p : Fin r ↪ J) (h : J → ℝ)
    (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hpos' : ∀ i, 0 < h i → ∃ j, p j = i)
    (hanti : StrictAnti (h ∘ p)) (hfix : (∃ i, opp i = i) → Odd (n + 1)) :
    letI := typeACoveredCompactChartedSpace Co ho
    letI := typeACoveredCompactLieGroup Co ho
    ∀ (d : (ℂ ⊗[ℝ] GroupLieAlgebra Iₒ Kc) ≃ₗ⁅ℂ⁆
        skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (hd : ∀ i, d (Complex.I ⊗ₜ[ℝ] Z (f i)) = orthogonalPairingRootVector opp ho' (p i) (p i)),
    let μ := evenCliffordCompactRepresentation s e ρ
    let hμ := isSmoothFiniteRepresentation_evenCliffordCompact s Co ho e ρ
    HasPairedCompactHighestWeight p opp ho' h d inferInstance μ hμ
      (fun i ↦ (typeAGenuinePetiteDoubledWeight r 0 b.val i : ℂ) / 2) := by
  letI := typeACoveredCompactChartedSpace Co ho
  letI := typeACoveredCompactLieGroup Co ho
  letI : ConnectedSpace Kc := connectedSpace_typeA_coveredCompact C hp
  intro d hd μ hμ
  have hfull (q : U) : γ q (2 * Real.pi) = (Co).z := by
    apply e.injective
    apply Subtype.ext
    rw [typeACoveredCompact_rotation_clifford s hs Co ho e hx, hz,
      show (2 * Real.pi) / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    simp
  have hsq (i : Fin r) : μ (γ (f i) Real.pi) * μ (γ (f i) Real.pi) = -1 := by
    rw [← map_mul, ← typeACoveredCompactPlaneRotation_add Co ho, ← two_mul, hfull]
    exact LinearMap.ext hgen
  have hχ (H : Even (n + 1)) (v : δ) :
      μ ((Finset.univ.toList.map (fun i : Fin r ↦ γ (f i) Real.pi)).prod) v =
        ((-Complex.I) ^ r * (if b.val then -1 else 1)) • v := by
    let Ω := spinCliffordVolume («J» := J) s (by simpa using H)
    have hΩ : evenCliffordSpinInclusion (e ((Finset.univ.toList.map
        (fun i : Fin r ↦ γ (f i) Real.pi)).prod)) = (s ^ r) • Ω :=
      Subtype.ext (spinCliffordVolume_eq_consecutiveHalfRotations s hs Co ho e hx f hf₀ hf₁ H)
    change ρ (evenCliffordSpinInclusion (e _)) v = _
    rw [hΩ, map_smul, hvol H, LinearMap.smul_apply, LinearMap.smul_apply,
      Module.End.one_apply, ← algebraMap_smul ℂ (s ^ r), map_pow, smul_smul]
    congr 1
    have hss : (s : ℂ) * (s : ℂ) = 1 := by rcases hs with hs | hs <;> norm_num [hs]
    simp only [Complex.coe_algebraMap, ← mul_assoc]
    rw [← mul_pow, hss, one_pow, one_mul]
  have hne : b.val = true → ∀ i, opp i ≠ i := fun h i hct ↦
    (Nat.not_even_iff_odd.mpr (hfix ⟨i, hct⟩)) (b.property h)
  have hlev := hasRepresentationLevelAtMost_evenCliffordCompact s Co ho e ρ hs hx hμ
  obtain ⟨v, hv, hv'⟩ := exists_typeA_spin_signs_on_covered_planes Co ho f hf₀ hf₁
    hfull (by omega : 1 ≤ n) μ hgen b hχ 0 (by omega)
  have hsign (i : Fin r) : (Complex.I • μ (γ (f i) Real.pi)) v =
      (if b.val = true ∧ i.val + 1 = r then (-1 : ℂ) else 1) • v := by
    by_cases H : Even (n + 1)
    · simpa [H] using hv' i
    · have hb : b.val = false := Bool.eq_false_iff.mpr (fun hb ↦ H (b.property hb))
      simpa [H, hb] using hv' i
  have hw := typeAGenuinePetite_spin_highestWeight_of_pseudospherical p opp ho' h
    hh hinj hpos hpos' hanti b.val hne d inferInstance μ hμ (fun i t ↦ γ (f i) t)
    (fun i ↦ contMDiff_typeACoveredCompactPlaneRotation Co ho (f i)) (fun i ↦ h₀ (f i))
    (fun i ↦ typeACoveredCompactPlaneRotation_add Co ho (f i))
    (fun i ↦ typeACoveredCompactPlaneRotation_four_pi Co ho (f i))
    hd (fun i ↦ hlev.2 (f i)) hsq v hv hsign
  exact ⟨v, hv, hw.1, hw.2⟩

include hz in
/-- In odd exterior degree conjugation by the last Clifford coordinate
changes the spin sign in even dimension. The action remains genuine. -/
theorem typeDSpinExteriorTargetAction_character
    (δ : FDRep ℂ Mc) (ρ : Cl₀ →ₐ[ℝ] Module.End ℂ δ)
    (hgen : (Co).IsGenuine (evenCliffordCompactRepresentation s e ρ))
    (b : TypeASpinLabel n)
    (hvol : ∀ H : Even (n + 1),
      ρ (spinCliffordVolume s (by simpa using H)) =
        ((s : ℂ) ^ r * (-Complex.I) ^ r * (if b.val then -1 else 1)) • (1 : Module.End ℂ δ))
    (hs : s ≠ 0) (k : ℕ) :
    let w := spinDegreeCorrectionUnit s hs (Fin.last n) k
    let hw := spinDegreeCorrectionUnit_involute s hs (Fin.last n) k
    let ρ' := ρ.comp (evenCliffordConjugation w ((-1 : ℝ) ^ k) (spinDegreeSign_sq k) hw)
    (Co).IsGenuine (evenCliffordCompactRepresentation s e ρ') ∧
    ∀ H : Even (n + 1),
      ρ' (spinCliffordVolume s (by simpa using H)) =
        ((s : ℂ) ^ r * (-Complex.I) ^ r * (if typeAPetiteLastNegative b k then -1 else 1)) •
          (1 : Module.End ℂ δ) := by
  intro w hw ρ'
  constructor
  · intro v
    change ρ' (evenCliffordSpinInclusion (e (Co).z)) v = -v
    have h : evenCliffordSpinInclusion (e (Co).z) = (-1 : Cl₀) := Subtype.ext hz
    rw [h, map_neg, map_one, LinearMap.neg_apply, Module.End.one_apply]
  · intro H
    change ρ (evenCliffordConjugation w ((-1 : ℝ)^k) (spinDegreeSign_sq k) hw
      (spinCliffordVolume s _)) = _
    rw [evenCliffordConjugation_spinCliffordVolume hs (Fin.last n) k,
      map_smul, hvol H, ← algebraMap_smul ℂ ((-1 : ℝ) ^ k), map_pow, map_neg, map_one, smul_smul]
    congr 1
    rw [typeAPetiteLastNegative, if_pos H]
    rcases Nat.even_or_odd k with hk | hk
    · cases hb : b.val <;> simp [hk.neg_one_pow, Nat.not_odd_iff_even.mpr hk, hb]
    · cases hb : b.val <;> simp [hk, hb, hk.neg_one_pow]

end Langlands.RealCoveringGroups
