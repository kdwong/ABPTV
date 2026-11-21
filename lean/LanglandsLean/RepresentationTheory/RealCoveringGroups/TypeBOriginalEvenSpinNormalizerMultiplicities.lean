import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalOddSpinNormalizerMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalEvenSpinScalarNonoccurrence

noncomputable section

open Matrix CliffordAlgebra Module Representation RealCoveringGroup LieAlgebra
open LieAlgebra.Orthogonal LieModule
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator BigOperators MonoidAlgebra

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 25

attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup
  LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

attribute [local instance] originalEvenRealModule originalEvenScalarTower
  originalEvenRealEndAlgebra originalEvenExteriorFinite originalEvenTensorGroup

private def originalEvenNormalizerCongr
    {H U V : Type*} [Group H] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (D : Subgroup H) [D.Normal]
    {α α' : Representation ℂ H U} {β β' : Representation ℂ H V}
    (hα : α = α') (hβ : β = β') :
    Representation.Equiv (normalizerMultiplicityRepresentation D α β)
      (normalizerMultiplicityRepresentation D α' β') := by
  subst α'
  subst β'
  exact Representation.Equiv.refl _

private def originalEvenNormalizerTransfer
    {H U V X : Type*} [groupH : Group H] [addU : AddCommGroup U] [moduleU : Module ℂ U]
    [addV : AddCommGroup V] [moduleV : Module ℂ V] [addX : AddCommGroup X] [moduleX : Module ℂ X]
    (D : Subgroup H) [D.Normal]
    {α α' : Representation ℂ H U} {β β' : Representation ℂ H V}
    {ν : Representation ℂ (H ⧸ D) X}
    (c : Representation.Equiv (normalizerMultiplicityRepresentation D α' β') ν)
    (hα : α = α') (hβ : β = β') :
    Representation.Equiv (normalizerMultiplicityRepresentation D α β) ν := by
  subst α'
  subst β'
  exact c

section OriginalEvenNormalizer

variable {n : ℕ}

variable {G E L R F : Type*}

variable [Group G]

variable [Group E]

variable [Group L]

variable [Group R]

variable [AddCommGroup F]

variable [Module ℂ F]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "emb" => (Function.Embedding.inr : J ↪ T)
local notation "Nm" => orthogonalProductSplitNormalizer emb
local notation "wm" => orthogonalProductSplitWeylAction emb
local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qr" => QuadraticMap.weightedSumSquares ℝ w
local notation "Qc" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b" => Pi.basisFun ℂ J
local notation "Ω" => normalizedCoordinateCliffordVolume Qc b

variable (C : AlgebraicDoubleCover G E)

variable (A K : Subgroup G)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ (Fin (n + 1))) ℝ) L)

variable (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)

local notation "Kt" => C.preimage K
local notation "At" => C.preimage A
local notation "N" => (Kt ⊓ Subgroup.normalizer (At : Set E) : Subgroup E)
local notation "D" => (At).subgroupOf N
local notation "Np" => (Nm).comap (CL.proj.prodMap CR.proj)
local notation "wp" => typeBSpinProductWeylAction CL CR
local notation "M" => (wm).ker

variable (e : L × R ≃* (C.preimage K))

variable (d : (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E) ≃* (orthogonalProductSplitNormalizer (Function.Embedding.inr : Fin (n + 1) ↪ Unit ⊕ Fin (n + 1))).comap (CL.proj.prodMap CR.proj))

variable (hd : ∀ z : ↥(C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E), (d z).val = e.symm ⟨z.val, z.property.1⟩)

variable (hker : (typeBSpinProductWeylAction CL CR).ker.comap d.toMonoidHom = (C.preimage A).subgroupOf (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E))

variable (u : (↥(C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E) ⧸ (C.preimage A).subgroupOf (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)) ≃* SignedPermutation (Fin (n + 1)))

variable (hu : ∀ z : ↥(C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E), u (QuotientGroup.mk z) = typeBSpinProductWeylAction CL CR (d z))

variable (ER : R ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))

variable (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ ((Fin (n + 1)) → ℝ)))

variable (he : Even (Fintype.card (Fin (n + 1))))

local notation "t" => (((CL.proj.prodMap CR.proj).subgroupComap Nm).comp d.toMonoidHom)
local notation "s" => ER.toMonoidHom.comp ((MonoidHom.snd L R).comp
  (((Nm).comap (CL.proj.prodMap CR.proj)).subtype.comp d.toMonoidHom))
local notation "FR" => typeBRightEvenCliffordExteriorEquiv («J» := J) he
local notation "comm" => fun g ↦ normalizedCoordinateCliffordVolume_commute_even Qc b
  originalEvenCoordinate_ortho (complexCoordinateSpinUnit w (s g) : CliffordAlgebra Qc)
    (complexCoordinateSpinUnit_mem_even w (s g))
local notation "beta[" ε "]" => (algebraVolumeEigenspace FR
  ((realSpinComplexUnits w).comp s) Ω comm ε).toRepresentation
local notation "half[" ε "]" => typeBRightEvenCompactHalfSpin (n := n) ER he ε
local notation "HS[" ε "]" => ↥(((FR) Ω).eigenspace ε)

include hd in
set_option backward.isDefEq.respectTransparency false in
/-- The original right half-spin target restricts to the exact full
normalizer action used in the even Clifford multiplicity calculation. -/
theorem typeBOriginalEvenHalfSpin_normalizer_restriction (ε : ℂ) :
    compactNormalizerTypeRestriction At Kt (typeBOriginalRightCompactPullback e half[ε]) =
      beta[ε] := by
  apply MonoidHom.ext
  intro z
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change FR (complexCoordinateSpinUnit w (ER (e.symm ⟨z.val, z.property.1⟩).2) :
    CliffordAlgebra Qc) v.val = _
  rw [← hd z]
  rfl

include hd in
private theorem originalEven_tensorNormalizer_restriction
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ R W) (k : ℕ) :
    compactNormalizerTypeRestriction (F := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] W)) At Kt
      (typeBOriginalExteriorProductCompact CL e σ k) =
      Representation.tprod
        (((compactExteriorPowerRepresentation («ι» := T) k).comp
          ((MonoidHom.fst (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ)
            (Matrix.specialOrthogonalGroup J ℝ)).comp (Nm).subtype)).comp t)
        (compactNormalizerTypeRestriction At Kt (typeBOriginalRightCompactPullback e σ)) := by
  apply MonoidHom.ext
  intro z
  apply TensorProduct.ext'
  intro v x
  change TensorProduct.map _ _ (v ⊗ₜ[ℂ] x) = TensorProduct.map _ _ (v ⊗ₜ[ℂ] x)
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  exact congrArg (fun p : L × R ↦
    (compactExteriorPowerRepresentation («ι» := T) k) (CL.proj p.1) v ⊗ₜ[ℂ]
      σ (e.symm ⟨z.val, z.property.1⟩).2 x) (hd z).symm

include hd in
set_option backward.isDefEq.respectTransparency false in
/-- The actual original exterior and half-spin source has the full
normalizer restriction prescribed by the even Clifford theorem. -/
theorem typeBOriginalEvenExterior_normalizer_restriction (k : ℕ) (ε : ℂ) :
    compactNormalizerTypeRestriction (F := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) At Kt (typeBOriginalExteriorProductCompact CL e half[ε] k) =
      Representation.tprod
        (((compactExteriorPowerRepresentation («ι» := T) k).comp
          ((MonoidHom.fst (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) (Matrix.specialOrthogonalGroup J ℝ)).comp (Nm).subtype)).comp t) beta[ε] := by
  rw [originalEven_tensorNormalizer_restriction C A K CL CR e d hd half[ε] k]
  rw [typeBOriginalEvenHalfSpin_normalizer_restriction C A K CL CR e d hd ER he ε]

variable (δ : Representation ℂ ↥(C.preimage A ⊓ C.preimage K) F)

variable (μ₀ : Representation ℂ (C.preimage K) F)

variable (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : (C.preimage A ⊓ C.preimage K) ≤ (C.preimage K))) = δ)

variable (γ : ℂ)

variable (T₀ : Representation.Equiv μ₀
  (typeBOriginalRightCompactPullback e (typeBRightEvenCompactHalfSpin (n := n) ER he γ)))

include hker hu hxER he in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private def originalEvenMultiplicityOfRestrictions
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (FockEquiv : CliffordAlgebra Qc ≃ₐ[ℂ] Module.End ℂ X)
    (ε : ℂ) (hε : ε * ε = 1) (k m : ℕ)
    (hk : 2 * k ≤ Fintype.card J) (hm : 2 * m ≤ Fintype.card J)
    (hkm : k = m ∨ k = m + 1) (hpar : (-1 : ℂ)^m * ε = γ)
    (compactSource : Representation ℂ Kt ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε)))
    (compactTarget : Representation ℂ Kt ↥((FockEquiv Ω).eigenspace γ))
    (Tν : Representation.Equiv μ₀ compactTarget)
    (hsource : compactNormalizerTypeRestriction
      (F := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε))) At Kt compactSource =
      Representation.tprod
        (((compactExteriorPowerRepresentation («ι» := T) k).comp
          ((MonoidHom.fst (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ)
            (Matrix.specialOrthogonalGroup J ℝ)).comp (Nm).subtype)).comp t)
        (algebraVolumeEigenspace FockEquiv ((realSpinComplexUnits w).comp s) Ω comm ε).toRepresentation)
    (htarget : compactNormalizerTypeRestriction (F := ↥((FockEquiv Ω).eigenspace γ)) At Kt compactTarget =
      (algebraVolumeEigenspace FockEquiv ((realSpinComplexUnits w).comp s) Ω comm γ).toRepresentation) :
    Representation.Equiv
      (compactMultiplicityRepresentation
        (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε))) (μ := compactSource) hδ)
      ((signedSubsetRepresentation («ι» := J)
        (if k = m then m else Fintype.card J - m)).comp u.toMonoidHom) := by
  let a := compactMultiplicityRepresentation_targetEquivNormalizer
    (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε))) (W := ↥((FockEquiv Ω).eigenspace γ)) At Kt
    δ μ₀ (compactSource)
    (compactTarget) hδ Tν
  have ht := typeBOriginalTable_matrixCartan_image C A K CL CR d hker
  let c := typeBSpinEvenExteriorMultiplicityEquiv w s D t ht
    originalEvenCoordinate_ortho originalEvenCoordinate_norm he
    (typeBCoveredNormalizerRightSpin_vector_general CL CR d ER hxER) FockEquiv ε γ hε k m hk hm hkm hpar
  let φ := QuotientGroup.map D M t ((Subgroup.map_le_iff_le_comap).mp ht.le)
  let E : Representation.Equiv
      (((signedSubsetRepresentation («ι» := J)
        (if k = m then m else Fintype.card J - m)).comp
        (typeB_splitWeylEquiv («J» := J)).toMonoidHom).comp φ)
      ((signedSubsetRepresentation («ι» := J)
        (if k = m then m else Fintype.card J - m)).comp u.toMonoidHom) :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun z ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      apply LinearMap.ext
      intro v
      change (signedSubsetRepresentation («ι» := J)
          (if k = m then m else Fintype.card J - m))
          (typeBSpinProductWeylAction CL CR (d g)) v =
        (signedSubsetRepresentation («ι» := J)
          (if k = m then m else Fintype.card J - m)) (u (QuotientGroup.mk g)) v
      rw [hu g]
  let normalizerEquiv := originalEvenNormalizerTransfer
    (U := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε))) (V := ↥((FockEquiv Ω).eigenspace γ))
    (X := Set.powersetCard J (if k = m then m else Fintype.card J - m) → ℂ)
    (addU := inferInstance) (moduleU := inferInstance)
    (addV := inferInstance) (moduleV := inferInstance)
    (addX := inferInstance) (moduleX := inferInstance)
    (α := compactNormalizerTypeRestriction
      (F := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] ↥((FockEquiv Ω).eigenspace ε))) At Kt
      (compactSource))
    (β := compactNormalizerTypeRestriction (F := ↥((FockEquiv Ω).eigenspace γ)) At Kt
      (compactTarget))
    (α' := Representation.tprod
      (((compactExteriorPowerRepresentation («ι» := T) k).comp
        ((MonoidHom.fst (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ)
          (Matrix.specialOrthogonalGroup J ℝ)).comp (Nm).subtype)).comp t) (algebraVolumeEigenspace FockEquiv ((realSpinComplexUnits w).comp s) Ω comm ε).toRepresentation)
    (β' := (algebraVolumeEigenspace FockEquiv ((realSpinComplexUnits w).comp s) Ω comm γ).toRepresentation) D (c.trans E)
    hsource
    htarget
  exact a.trans normalizerEquiv

include hd hker hu hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- The full original even-dimensional multiplicity. The permitted equality
degree includes the right middle-Hodge case. -/
def typeBOriginalEvenExteriorMultiplicityEquiv
    (ε : ℂ) (hε : ε * ε = 1) (k m : ℕ)
    (hk : 2 * k ≤ Fintype.card J) (hm : 2 * m ≤ Fintype.card J)
    (hkm : k = m ∨ k = m + 1) (hpar : (-1 : ℂ)^m * ε = γ) :
    Representation.Equiv
      (compactMultiplicityRepresentation
        (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
      ((signedSubsetRepresentation («ι» := J)
        (if k = m then m else Fintype.card J - m)).comp u.toMonoidHom) := by
  exact originalEvenMultiplicityOfRestrictions
    (C := C) (A := A) (K := K) (CL := CL) (CR := CR) (d := d)
    (hker := hker) (u := u) (hu := hu) (ER := ER) (hxER := hxER) (he := he)
    (δ := δ) (μ₀ := μ₀) (hδ := hδ) (γ := γ)
    FR ε hε k m hk hm hkm hpar
    (typeBOriginalExteriorProductCompact CL e half[ε] k)
    (typeBOriginalRightCompactPullback e half[γ]) T₀
    (typeBOriginalEvenExterior_normalizer_restriction C A K CL CR e d hd ER he k ε)
    (typeBOriginalEvenHalfSpin_normalizer_restriction C A K CL CR e d hd ER he γ)

include hd hker hu hxER in
/-- The equal-degree parity gives the signed k-subset representation. -/
def typeBOriginalEvenExterior_equalParityMultiplicity
    (ε : ℂ) (hε : ε * ε = 1) (k : ℕ)
    (hk : 2 * k ≤ Fintype.card J) (hpar : (-1 : ℂ)^k * ε = γ) :
    Representation.Equiv
      (compactMultiplicityRepresentation
        (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
      ((signedSubsetRepresentation («ι» := J) k).comp u.toMonoidHom) := by
  let degreeEquivalence (j : ℕ) := Representation.Equiv
    (compactMultiplicityRepresentation
      (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε]))
      (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
    ((signedSubsetRepresentation («ι» := J) j).comp u.toMonoidHom)
  have hindex : (if k = k then k else Fintype.card J - k) = k := if_pos rfl
  exact (congrArg degreeEquivalence hindex).mp (typeBOriginalEvenExteriorMultiplicityEquiv
    C A K CL CR e d hd hker u hu ER hxER he δ μ₀ hδ γ T₀
    ε hε k k hk hk (Or.inl rfl) hpar)

include hd hker hu hxER in
/-- The adjacent-degree parity gives the signed complementary-subset representation. -/
def typeBOriginalEvenExterior_oppositeParityMultiplicity
    (ε : ℂ) (hε : ε * ε = 1) (k : ℕ) (hk₀ : 0 < k)
    (hk : 2 * k ≤ Fintype.card J) (hpar : (-1 : ℂ)^(k - 1) * ε = γ) :
    Representation.Equiv
      (compactMultiplicityRepresentation
        (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
      ((signedSubsetRepresentation («ι» := J) (Fintype.card J + 1 - k)).comp u.toMonoidHom) := by
  have hneq : k ≠ k - 1 := by omega
  have hdegree : Fintype.card J - (k - 1) = Fintype.card J + 1 - k := by omega
  let degreeEquivalence (j : ℕ) := Representation.Equiv
    (compactMultiplicityRepresentation
      (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε]))
      (μ := typeBOriginalExteriorProductCompact CL e half[ε] k) hδ)
    ((signedSubsetRepresentation («ι» := J) j).comp u.toMonoidHom)
  have hindex : (if k = k - 1 then k - 1 else Fintype.card J - (k - 1)) =
      Fintype.card J + 1 - k := by rw [if_neg hneq, hdegree]
  exact (congrArg degreeEquivalence hindex).mp (typeBOriginalEvenExteriorMultiplicityEquiv
    C A K CL CR e d hd hker u hu ER hxER he δ μ₀ hδ γ T₀
    ε hε k (k - 1) hk (by omega) (Or.inr (by omega)) hpar)

include hd hker hu hxER hδ T₀ in
/-- Both parity alternatives give nonzero original Cartan quotient maps. -/
theorem typeBOriginalEvenExterior_occurs
    (ε : ℂ) (hε : ε * ε = 1) (k : ℕ) (hk₀ : 0 < k)
    (hk : 2 * k ≤ Fintype.card J)
    (hpar : (-1 : ℂ)^k * ε = γ ∨ (-1 : ℂ)^(k - 1) * ε = γ) :
    ∃ f : CompactMultiplicity (V := ((⋀[ℂ]^k (T → ℂ)) ⊗[ℂ] HS[ε])) At Kt δ (typeBOriginalExteriorProductCompact CL e half[ε] k),
      f ≠ 0 := by
  rcases hpar with hpar | hpar
  · letI := typeBOriginalSignedSubset_nontrivial («J» := J) k (by omega)
    exact typeBOriginalMultiplicity_nonzero_of_equiv At Kt hδ _
      (typeBOriginalEvenExterior_equalParityMultiplicity C A K CL CR e d hd hker u hu
        ER hxER he δ μ₀ hδ γ T₀ ε hε k hk hpar)
  · letI := typeBOriginalSignedSubset_nontrivial («J» := J) (Fintype.card J + 1 - k) (by omega)
    exact typeBOriginalMultiplicity_nonzero_of_equiv At Kt hδ _
      (typeBOriginalEvenExterior_oppositeParityMultiplicity C A K CL CR e d hd hker u hu
        ER hxER he δ μ₀ hδ γ T₀ ε hε k hk₀ hk hpar)

end OriginalEvenNormalizer

end Langlands.RealCoveringGroups
