import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalBasedWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalNormalizerMultiplicityData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizerMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizerTensor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinTableSixStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinOddExteriorMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinEvenExteriorMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NegativeCoordinateCliffordRealizations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalLeftFactorRows
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCompactSpinTarget
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoRowRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorIntertwining

/-!
# The Weyl multiplicities of the table rows on the original cover

The calculation on the product of the two spin groups gives the
multiplicity of Definition 10.5 under the signed Weyl isomorphism furnished
by the same compact product. Both middle Hodge eigenspaces are allowed.
-/

noncomputable section

open CliffordAlgebra Matrix Module Representation RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
attribute [local instance] tensorAddCommGroup

private def signedSubsetDegreeEquiv {H I : Type*} [Group H] [Fintype I] [DecidableEq I]
    (u : H →* SignedPermutation I) {k l : ℕ} (h : k = l) :
    Representation.Equiv ((signedSubsetRepresentation (ι := I) k).comp u)
      ((signedSubsetRepresentation (ι := I) l).comp u) := by
  subst l
  exact Representation.Equiv.refl _

private def signedSubsetProductDegreeEquiv {H I : Type*}
    [Group H] [Fintype I] [DecidableEq I]
    (u : H →* SignedPermutation I) (k : ℕ) {d l : ℕ} (h : d = l) :
    Representation.Equiv
      (((signedSubsetRepresentation (ι := I) k).prod (signedSubsetRepresentation d)).comp u)
      (((signedSubsetRepresentation (ι := I) k).prod (signedSubsetRepresentation l)).comp u) := by
  subst l
  exact Representation.Equiv.refl _

variable {n : ℕ} {E L R : Type} [Group E] [Group L] [Group R]
variable {F U V : Type*}
  [AddCommGroup F] [Module ℂ F] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

set_option hygiene false in
local notation "J" => Fin (n + 1)
set_option hygiene false in
local notation "P" => Unit ⊕ J
set_option hygiene false in
local notation "Pₗ" => Unit ⊕ₗ J
local notation "dim" => Fintype.card J
set_option hygiene false in
local notation "w" => fun _ : J ↦ (-1 : ℝ)
set_option hygiene false in
local notation "Qℝ" => QuadraticMap.weightedSumSquares ℝ w
set_option hygiene false in
local notation "Qℂ" => QuadraticMap.weightedSumSquares ℂ (fun j : J ↦ (w j : ℂ))
local notation "SO[" I "]" => (Matrix.specialOrthogonalGroup I ℝ : Type)
set_option hygiene false in
local notation "insertRight" => (Function.Embedding.inr : J ↪ P)
set_option hygiene false in
local notation "Nₘ" => orthogonalProductSplitNormalizer insertRight
set_option hygiene false in
local notation "wₘ" => orthogonalProductSplitWeylAction insertRight

variable (A K : Subgroup E) (CL : AlgebraicDoubleCover SO[P] L) (CR : AlgebraicDoubleCover SO[J] R)
set_option hygiene false in
local notation "N" => K ⊓ Subgroup.normalizer (A : Set E)
set_option hygiene false in
local notation "W" => ↥N ⧸ A.subgroupOf N
set_option hygiene false in
local notation "p" => CL.proj.prodMap CR.proj
set_option hygiene false in
local notation "N₀" => (Nₘ).comap p
set_option hygiene false in
local notation "t" => (p).subgroupComap Nₘ
set_option hygiene false in
local notation "w₀" => (wₘ).comp t
local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "leftProjection" => CL.proj.comp (MonoidHom.fst L R)
local notation "cartanImage" => typeB_compactProductNormalizerProjection_map_cartan CL CR
local notation "q" =>
  QuotientGroup.map (w₀).ker (wₘ).ker t ((Subgroup.map_le_iff_le_comap).mp (cartanImage).le)

private theorem signedQuotientOfCompactProduct :
    (typeB_splitWeylEquiv («J» := J)).toMonoidHom.comp q = QuotientGroup.kerLift w₀ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

private theorem exteriorRow_coordinate_ortho (i j : J) (hij : i ≠ j) :
    (Qℂ).IsOrtho (Pi.basisFun ℂ J i) (Pi.basisFun ℂ J j) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_ortho i j hij

private theorem exteriorRow_coordinate_sq (i : J) : Qℂ (Pi.basisFun ℂ J i) = -1 := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using negativeComplexCoordinate_sq i

variable (e : L × R ≃* K) (dN : ↥N ≃* N₀) (u : W ≃* SignedPermutation J)
  (hdN : ∀ g : ↥N, (dN g).val = e.symm ⟨g.val, g.property.1⟩)
  (hker : (w₀).ker.comap dN.toMonoidHom = A.subgroupOf N)
  (hu : ∀ g : ↥N, u (QuotientGroup.mk g) = w₀ (dN g))
  (eR : R ≃* spinGroup Qℝ)
  (heR : ∀ r : R, (CR.proj r).val =
    LinearMap.toMatrixAlgEquiv' (spinVectorAction Qℝ (eR r) : Module.End ℝ (J → ℝ)))

local notation "spinOnNormalizer" =>
  typeBCoveredNormalizerRightSpin CL CR (MulEquiv.refl N₀) eR

include heR in
private theorem spinOnProductNormalizer_vector (g : N₀) :
    (complexCoordinateSpinIsometry w (spinOnNormalizer g)).toLinearMap =
      ((algebraMap ℝ ℂ).mapMatrix (t g).val.2.val).toLin' :=
  typeBCoveredNormalizerRightSpin_vector CL CR (MulEquiv.refl N₀) eR heR g

set_option backward.isDefEq.respectTransparency false in
/-- A compact equivalence on the covering product identifies the
original representation with the pullback to the original group. -/
def compactRepresentationEquiv_of_product
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (μ : Representation ℂ K U) {π : Representation ℂ (L × R) X}
    (eμ : Representation.Equiv (μ.comp e.toMonoidHom) π) :
    μ.Equiv (π.comp e.symm.toMonoidHom) := by
  refine Representation.Equiv.mk eμ.toLinearEquiv (fun k ↦ ?_)
  have hk := eμ.isIntertwining' (e.symm k)
  change eμ.toLinearMap.comp (μ (e (e.symm k))) = _ at hk
  rwa [e.apply_symm_apply] at hk

set_option backward.isDefEq.respectTransparency false in
private def compactTensorEquivOfFactors
    {X Y X' Y' : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup X'] [Module ℂ X'] [AddCommGroup Y'] [Module ℂ Y']
    (μ : Representation ℂ K U) {leftRep : Representation ℂ L X} {rightRep : Representation ℂ R Y}
    {ρ₁ : Representation ℂ L X'} {ρ₂ : Representation ℂ R Y'}
    (eμ : Representation.Equiv (μ.comp e.toMonoidHom)
      (Representation.tprod (leftRep.comp (MonoidHom.fst L R)) (rightRep.comp (MonoidHom.snd L R))))
    (h₁ : leftRep.Equiv ρ₁) (h₂ : rightRep.Equiv ρ₂) :
    μ.Equiv ((Representation.tprod (ρ₁.comp (MonoidHom.fst L R))
      (ρ₂.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom) := by
  let i := tensorIntertwiningMapComp (MonoidHom.fst L R) (MonoidHom.snd L R)
    h₁.toIntertwiningMap h₂.toIntertwiningMap
  let T := eμ.trans (i.ofBijective (TensorProduct.congr h₁.toLinearEquiv h₂.toLinearEquiv).bijective)
  exact compactRepresentationEquiv_of_product (K := K) (e := e) (μ := μ) T

variable (f : CliffordAlgebra.even Qℂ ≃ₐ[ℂ] Module.End ℂ V)
local notation "oddSpin" => f.toAlgHom.toMonoidHom.comp
  ((Units.coeHom _).comp ((realSpinComplexEvenUnits w).comp eR.toMonoidHom))
local notation "β" => (oddSpin).comp (MonoidHom.snd L R)
local notation "Q[" d "]" => signedSubsetRepresentation (ι := J) d
local notation "rowAction[" r "]" => (r : TypeBSpinTableSixRow n).weylRepresentation.ρ.comp u.toMonoidHom

include hdN hker hu heR in
set_option backward.isDefEq.respectTransparency false in
/-- The multiplicity for an ordinary odd exterior row on the original
cover consists of the two signed subset representations in Table 6. -/
def typeB_originalOddExteriorMultiplicityEquiv
    (hOdd : Odd dim) (k : ℕ) (hk : 0 < k) (hk' : 2 * k < dim)
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K U)
    (hδ : κ.comp iM = δ)
    (eκ : κ.Equiv ((β).comp e.symm.toMonoidHom))
    (eμ : μ.Equiv ((Representation.tprod ((compactExteriorPowerRepresentation (ι := P) k).comp
      leftProjection) β).comp e.symm.toMonoidHom)) :
    Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ)
      ((Q[k].prod Q[dim + 1 - k]).comp u.toMonoidHom) := by
  let V₀ := (⋀[ℂ]^k (P → ℂ)) ⊗[ℂ] V
  let μ₀ : Representation ℂ (L × R) V₀ :=
    Representation.tprod ((compactExteriorPowerRepresentation (ι := P) k).comp leftProjection) β
  let σ := Q[k].prod Q[dim + 1 - k]
  have hμ : Representation.Equiv μ (μ₀.comp e.symm.toMonoidHom) := eμ
  refine typeB_compactMultiplicityEquiv_of_originalNormalizerComparison
    A K CL CR e dN u hdN hker hu (V₀ := V₀) δ κ μ hδ β μ₀ eκ hμ σ ?_
  have row := typeBSpinOddExteriorMultiplicityEquiv w spinOnNormalizer (w₀).ker t cartanImage
    exteriorRow_coordinate_ortho exteriorRow_coordinate_sq hOdd
    (spinOnProductNormalizer_vector CL CR eR heR) f k hk hk'
  change Representation.Equiv
    (normalizerMultiplicityRepresentation (F := V₀) (V := V) (w₀).ker
      (μ₀.comp (N₀).subtype) ((β).comp (N₀).subtype))
    (σ.comp ((typeB_splitWeylEquiv («J» := J)).toMonoidHom.comp q)) at row
  rwa [signedQuotientOfCompactProduct CL CR] at row

include hdN hker hu heR in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Each middle Hodge eigenspace in odd rank gives the signed subset
multiplicity in the middle exterior degree on the original cover. -/
def typeB_originalOddMiddleMultiplicityEquiv
    (m : ℕ) (hm : dim = 2 * m + 1) (a : ℂ) (ha : a * a = (-1 : ℂ) ^ (m + 1))
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K U)
    (hδ : κ.comp iM = δ)
    (eκ : κ.Equiv ((β).comp e.symm.toMonoidHom)) :
    let hk : 2 * (m + 1) = Fintype.card Pₗ := by simp at hm ⊢; omega
    let S := compactMiddleExteriorEigenspace («J» := Pₗ) (m + 1) hk a
    letI : AddCommGroup S.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
    let μ₀ := Representation.tprod (S.toRepresentation.comp leftProjection) β
    μ.Equiv (μ₀.comp e.symm.toMonoidHom) →
      Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ)
        ((Q[m + 1]).comp u.toMonoidHom) := by
  intro hk S
  letI : AddCommGroup S.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
  intro μ₀ eμ
  refine typeB_compactMultiplicityEquiv_of_originalNormalizerComparison
    A K CL CR e dN u hdN hker hu δ κ μ hδ β μ₀ eκ eμ (Q[m + 1]) ?_
  have row := typeBSpinOddMiddleMultiplicityEquiv w spinOnNormalizer (w₀).ker t cartanImage
    exteriorRow_coordinate_ortho exteriorRow_coordinate_sq
    (spinOnProductNormalizer_vector CL CR eR heR) f m hm a ha
  change Representation.Equiv (normalizerMultiplicityRepresentation (w₀).ker (μ₀.comp (N₀).subtype)
    ((β).comp (N₀).subtype))
    ((Q[m + 1]).comp ((typeB_splitWeylEquiv («J» := J)).toMonoidHom.comp q)) at row
  rwa [signedQuotientOfCompactProduct CL CR] at row

include hdN hker hu heR in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- A positive-degree left exterior factor and the odd right spin factor
give an actual row of Table 6 for the prescribed inducing label. -/
theorem typeB_originalOddExteriorTableRow
    (ho : Odd (n + 1)) (label : TypeASpinLabel n) (negative : Bool)
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K U)
    (hδ : κ.comp iM = δ) (eκ : κ.Equiv ((β).comp e.symm.toMonoidHom))
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (leftRep : Representation ℂ L X) (rightRep : Representation ℂ R Y)
    (eμ : Representation.Equiv (μ.comp e.toMonoidHom)
      (Representation.tprod (leftRep.comp (MonoidHom.fst L R)) (rightRep.comp (MonoidHom.snd L R))))
    (eRight : rightRep.Equiv oddSpin)
    (k : ℕ) (hk : 0 < k)
    (hLeft : (2 * k < Fintype.card Pₗ ∧ Nonempty (leftRep.Equiv
      ((compactExteriorPowerRepresentation (ι := Pₗ) k).comp CL.proj))) ∨
      ∃ (h : 2 * k = Fintype.card Pₗ) (a : ℂ), a * a = (-1 : ℂ) ^ k ∧
        Nonempty (leftRep.Equiv ((compactMiddleExteriorEigenspace («J» := Pₗ) k h a).toRepresentation.comp
          CL.proj))) :
    ∃ r : TypeBSpinTableSixRow n, r.inducingLabel = label ∧
      Nonempty (Representation.Equiv
        (compactMultiplicityRepresentation (A := A) (K := K) (F := F) (V := U) (μ := μ) hδ)
        rowAction[r]) := by
  have hlabel : label.val = false := by
    cases h : label.val
    · rfl
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) (label.property h))
  obtain ⟨m, hm⟩ := ho
  have hdim : dim = 2 * m + 1 := by simp only [Fintype.card_fin]; omega
  have hcard : Fintype.card Pₗ = dim + 1 := by simp [Nat.add_comm]
  have ho' : Odd (n + 1) := ⟨m, hm⟩
  rcases hLeft with ⟨h, ⟨eLeft⟩⟩ | ⟨h, a, ha, ⟨eLeft⟩⟩
  · have hsmall : 2 * k < dim := by omega
    have hTensor := compactTensorEquivOfFactors (K := K) (e := e) (μ := μ)
      (leftRep := leftRep) (rightRep := rightRep)
      (ρ₁ := (compactExteriorPowerRepresentation (ι := Pₗ) k).comp CL.proj)
      (ρ₂ := oddSpin) eμ eLeft eRight
    have eq := typeB_originalOddExteriorMultiplicityEquiv (A := A) (K := K) (CL := CL)
      (CR := CR) (e := e) (dN := dN) (u := u) (hdN := hdN) (hker := hker) (hu := hu)
      (eR := eR) (heR := heR) (f := f)
      (by simpa only [Fintype.card_fin] using ho') k hk hsmall δ κ μ hδ eκ hTensor
    let r := TypeBSpinTableSixRow.oddExterior ho' k ⟨hk, by
      simp only [Fintype.card_fin] at hsmall
      omega⟩
    refine ⟨r, Subtype.ext hlabel.symm, ⟨?_⟩⟩
    have hd : dim + 1 - k = n + 2 - k := by simp only [Fintype.card_fin]
    have eq' := eq.trans (signedSubsetProductDegreeEquiv u.toMonoidHom k hd)
    simpa only [r, TypeBSpinTableSixRow.weylRepresentation, FDRep.of_ρ'] using eq'
  · have hk' : k = m + 1 := by omega
    subst k
    let H := compactMiddleExteriorEigenspace («J» := Pₗ) (m + 1) h a
    letI : AddCommGroup H.toSubmodule := Module.addCommMonoidToAddCommGroup ℂ
    have hTensor := compactTensorEquivOfFactors (K := K) (e := e) (μ := μ)
      (leftRep := leftRep) (rightRep := rightRep)
      (ρ₁ := H.toRepresentation.comp CL.proj) (ρ₂ := oddSpin) eμ eLeft eRight
    have eq := typeB_originalOddMiddleMultiplicityEquiv A K CL CR e dN u hdN hker hu eR heR f
      m hdim a ha δ κ μ hδ eκ hTensor
    let r := TypeBSpinTableSixRow.oddMiddle ho' negative
    have hd : (n + 2) / 2 = m + 1 := by omega
    refine ⟨r, Subtype.ext hlabel.symm, ⟨?_⟩⟩
    have eq' := eq.trans (signedSubsetDegreeEquiv u.toMonoidHom hd.symm)
    simpa only [r, TypeBSpinTableSixRow.weylRepresentation, FDRep.of_ρ'] using eq'

local notation "volume" => normalizedCoordinateCliffordVolume Qℂ (Pi.basisFun ℂ J)
local notation "volumeCommutes" => fun r : R ↦ normalizedCoordinateCliffordVolume_commute_even
  Qℂ (Pi.basisFun ℂ J) exteriorRow_coordinate_ortho
  (complexCoordinateSpinUnit w (eR r) : CliffordAlgebra Qℂ)
  (complexCoordinateSpinUnit_mem_even w (eR r))
local notation "rightVolumeSpace[" b "," ε "]" =>
  algebraVolumeEigenspace b ((realSpinComplexUnits w).comp eR.toMonoidHom)
    volume volumeCommutes ε
local notation "rightHalfSpin[" b "," ε "]" =>
  (rightVolumeSpace[b, ε]).toRepresentation
local notation "halfSpin[" b "," ε "]" =>
  (rightHalfSpin[b, ε]).comp (MonoidHom.snd L R)

include hdN hker hu heR in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- The exterior row for even rank on the original cover. The signs of
the compact right factor and the inducing factor select the contributing
right degree. This includes the right middle Hodge contribution. -/
def typeB_originalEvenExteriorMultiplicityEquiv
    (hEven : Even dim) (b : CliffordAlgebra Qℂ ≃ₐ[ℂ] Module.End ℂ V)
    (ε γ : ℂ) (hε : ε * ε = 1)
    (k m : ℕ) (hk : 2 * k ≤ dim) (hm : 2 * m ≤ dim)
    (hkm : k = m ∨ k = m + 1) (hpar : (-1 : ℂ) ^ m * ε = γ)
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K U)
    (hδ : κ.comp iM = δ)
    (eκ : κ.Equiv ((halfSpin[b, γ]).comp e.symm.toMonoidHom))
    (eμ : μ.Equiv ((Representation.tprod ((compactExteriorPowerRepresentation (ι := P) k).comp
      leftProjection) halfSpin[b, ε]).comp e.symm.toMonoidHom)) :
    Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ)
      ((Q[if k = m then m else dim - m]).comp u.toMonoidHom) := by
  let V₀ := (⋀[ℂ]^k (P → ℂ)) ⊗[ℂ] ↥(rightVolumeSpace[b, ε]).toSubmodule
  let μ₀ : Representation ℂ (L × R) V₀ :=
    Representation.tprod ((compactExteriorPowerRepresentation (ι := P) k).comp
      leftProjection) halfSpin[b, ε]
  let σ := Q[if k = m then m else dim - m]
  have hμ : Representation.Equiv μ (μ₀.comp e.symm.toMonoidHom) := eμ
  refine typeB_compactMultiplicityEquiv_of_originalNormalizerComparison
    A K CL CR e dN u hdN hker hu (V₀ := V₀) δ κ μ hδ halfSpin[b, γ] μ₀ eκ hμ σ ?_
  have row := typeBSpinEvenExteriorMultiplicityEquiv w spinOnNormalizer (w₀).ker t cartanImage
    exteriorRow_coordinate_ortho exteriorRow_coordinate_sq hEven
    (spinOnProductNormalizer_vector CL CR eR heR) b ε γ hε k m hk hm hkm hpar
  change Representation.Equiv
    (normalizerMultiplicityRepresentation (F := V₀) (V := ↥(rightVolumeSpace[b, γ]).toSubmodule)
      (w₀).ker (μ₀.comp (N₀).subtype) ((halfSpin[b, γ]).comp (N₀).subtype))
    (σ.comp ((typeB_splitWeylEquiv («J» := J)).toMonoidHom.comp q)) at row
  rwa [signedQuotientOfCompactProduct CL CR] at row

include hdN hker hu heR in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- For positive exterior degree in even rank, the two possible inducing
signs give exactly the two signed subset multiplicities of Table 6. -/
theorem typeB_originalEvenExteriorMultiplicityAlternatives
    (hEven : Even dim) (b : CliffordAlgebra Qℂ ≃ₐ[ℂ] Module.End ℂ V)
    (ε γ : ℂ) (hε : ε * ε = 1) (hγ : γ * γ = 1)
    (k : ℕ) (hk : 0 < k) (hk' : 2 * k ≤ dim)
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K U)
    (hδ : κ.comp iM = δ)
    (eκ : κ.Equiv ((halfSpin[b, γ]).comp e.symm.toMonoidHom))
    (eμ : μ.Equiv ((Representation.tprod ((compactExteriorPowerRepresentation (ι := P) k).comp
      leftProjection) halfSpin[b, ε]).comp e.symm.toMonoidHom)) :
    (γ = (-1 : ℂ) ^ k * ε ∧
      Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ)
        ((Q[k]).comp u.toMonoidHom))) ∨
    (γ = (-1 : ℂ) ^ (k - 1) * ε ∧
      Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ)
        ((Q[dim + 1 - k]).comp u.toMonoidHom))) := by
  have hsq : ((-1 : ℂ) ^ k * ε) * ((-1 : ℂ) ^ k * ε) = 1 := by
    calc
      _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (ε * ε) := by ring
      _ = 1 := by rw [← mul_pow, hε]; norm_num
  rcases mul_self_eq_mul_self_iff.mp (hγ.trans hsq.symm) with h | h
  · refine Or.inl ⟨h, ⟨?_⟩⟩
    let d := typeB_originalEvenExteriorMultiplicityEquiv A K CL CR e dN u hdN hker hu eR heR
      hEven b ε γ hε k k hk' hk' (Or.inl rfl) h.symm δ κ μ hδ eκ eμ
    exact d.trans (signedSubsetDegreeEquiv u.toMonoidHom (if_pos rfl))
  · let m := k - 1
    have hkm : k = m + 1 := by dsimp [m]; omega
    have hpar : (-1 : ℂ) ^ m * ε = γ := by
      calc
        _ = -((-1 : ℂ) ^ (m + 1) * ε) := by rw [pow_succ]; ring
        _ = -((-1 : ℂ) ^ k * ε) := by rw [← hkm]
        _ = γ := h.symm
    have hm : 2 * m ≤ dim := by omega
    have hne : k ≠ m := by omega
    have hdegree : dim - m = dim + 1 - k := by omega
    refine Or.inr ⟨hpar.symm, ⟨?_⟩⟩
    let d := typeB_originalEvenExteriorMultiplicityEquiv A K CL CR e dN u hdN hker hu eR heR
      hEven b ε γ hε k m hk' hm (Or.inr hkm) hpar δ κ μ hδ eκ eμ
    exact d.trans (signedSubsetDegreeEquiv u.toMonoidHom (by rw [if_neg hne, hdegree]))

/-- The scalar of the normalized volume for the given half-spin sign. -/
def typeBHalfSpinSign (negative : Bool) : ℂ := if negative then -1 else 1

local notation "spinSign" => typeBHalfSpinSign

private theorem spinSign_mul_self (b : Bool) : spinSign b * spinSign b = 1 := by
  cases b <;> norm_num [typeBHalfSpinSign]

private theorem spinSign_injective : Function.Injective spinSign := by
  intro a b h
  cases a <;> cases b <;> norm_num [typeBHalfSpinSign] at *

/-- Multiplication by the degree sign changes the half-spin label by
exclusive disjunction with the parity of the degree. -/
theorem typeBHalfSpinSign_xor_parity (k : ℕ) (b : Bool) :
    spinSign (Bool.xor (decide (Odd k)) b) = (-1 : ℂ) ^ k * spinSign b := by
  by_cases h : Odd k
  · rw [h.neg_one_pow]
    cases b <;> simp [typeBHalfSpinSign, h, Bool.xor]
  · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]
    cases b <;> simp [typeBHalfSpinSign, h, Bool.xor]

/-- The right inducing factor has the normalized Clifford volume sign
specified by the label of Table 6. In odd dimension there is one spin type. -/
def TypeBOriginalRightSpinLabel {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (rep : Representation ℂ R Y) (label : TypeASpinLabel n) : Prop :=
  (∃ ho : Odd dim, label.val = false ∧ Nonempty (rep.Equiv
    ((typeBRightOddCliffordExteriorEquiv («J» := J) ho).toAlgHom.toMonoidHom.comp
      (typeBRightComplexCliffordHom eR)))) ∨
  (∃ he : Even dim, Nonempty (rep.Equiv
    ((evenCliffordVolumeAction Qℂ (Pi.basisFun ℂ J) exteriorRow_coordinate_ortho
      (typeBRightEvenCliffordExteriorEquiv («J» := J) he) (spinSign label.val)).toMonoidHom.comp
      (typeBRightComplexCliffordHom eR))))

include hdN hker hu heR in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The two exterior multiplicity alternatives in even rank yield rows
with the prescribed half-spin inducing label. -/
theorem typeB_originalEvenExteriorTableRow
    (he : Even (n + 1)) (b : CliffordAlgebra Qℂ ≃ₐ[ℂ] Module.End ℂ V)
    (label : TypeASpinLabel n) (negative : Bool)
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K U)
    (hδ : κ.comp iM = δ)
    (eκ : κ.Equiv ((halfSpin[b, spinSign label.val]).comp e.symm.toMonoidHom))
    {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (leftRep : Representation ℂ L X) (rightRep : Representation ℂ R Y)
    (eμ : Representation.Equiv (μ.comp e.toMonoidHom)
      (Representation.tprod (leftRep.comp (MonoidHom.fst L R)) (rightRep.comp (MonoidHom.snd L R))))
    (k : ℕ) (hk : 0 < k ∧ k ≤ (n + 1) / 2)
    (eLeft : leftRep.Equiv ((compactExteriorPowerRepresentation (ι := P) k).comp CL.proj))
    (eRight : rightRep.Equiv rightHalfSpin[b, spinSign negative]) :
    ∃ r : TypeBSpinTableSixRow n, r.inducingLabel = label ∧
      Nonempty (Representation.Equiv
        (compactMultiplicityRepresentation (A := A) (K := K) (F := F) (V := U) (μ := μ) hδ)
        rowAction[r]) := by
  have hk' : 2 * k ≤ dim := by simp only [Fintype.card_fin]; omega
  have hTensor := compactTensorEquivOfFactors (K := K) (e := e) (μ := μ)
    (leftRep := leftRep) (rightRep := rightRep)
    (ρ₁ := (compactExteriorPowerRepresentation (ι := P) k).comp CL.proj)
    (ρ₂ := rightHalfSpin[b, spinSign negative]) eμ eLeft eRight
  have hRow := typeB_originalEvenExteriorMultiplicityAlternatives A K CL CR e dN u hdN hker hu eR heR
    (by simpa only [Fintype.card_fin] using he) b (spinSign negative) (spinSign label.val)
    (spinSign_mul_self _) (spinSign_mul_self _) k hk.1 hk' δ κ μ hδ eκ hTensor
  rcases hRow with ⟨hs, ⟨d⟩⟩ | ⟨hs, ⟨d⟩⟩
  · let r := TypeBSpinTableSixRow.evenExterior he k hk negative
    refine ⟨r, Subtype.ext ?_, ⟨?_⟩⟩
    · apply spinSign_injective
      exact (typeBHalfSpinSign_xor_parity k negative).trans hs.symm
    · simpa only [r, TypeBSpinTableSixRow.weylRepresentation, FDRep.of_ρ'] using d
  · let r := TypeBSpinTableSixRow.evenExteriorOther he k hk negative
    have hp : (-1 : ℂ) ^ (k + 1) = (-1 : ℂ) ^ (k - 1) := by
      rw [show k + 1 = k - 1 + 2 by omega, pow_add]
      norm_num
    refine ⟨r, Subtype.ext ?_, ⟨?_⟩⟩
    · apply spinSign_injective
      rw [show (r.inducingLabel).val = Bool.xor (decide (Odd (k + 1))) negative from rfl,
        typeBHalfSpinSign_xor_parity, hp, hs]
    · have hd : dim + 1 - k = n + 2 - k := by simp only [Fintype.card_fin]
      have d' := d.trans (signedSubsetDegreeEquiv u.toMonoidHom hd)
      simpa only [r, TypeBSpinTableSixRow.weylRepresentation, FDRep.of_ρ'] using d'

section SingleFactor

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

local notation "Nᵣ" => typeBRightCompactNormalizer CR
local notation "Dᵣ" => (typeBRightCompactNormalizerPermutation CR).ker
local notation "uᵣ" => typeBRightCompactWeylEquiv CR
local notation "Γ" => CR.preimage (diagonalSignsToSpecialOrthogonal (ι := J)).range
local notation "rightProjection" => MonoidHom.snd L R

include hdN hker in
set_option backward.isDefEq.respectTransparency false in
/-- In the single-factor case a nonzero original multiplicity gives a
nonzero intertwiner on the actual right covering Cartan. -/
theorem exists_typeB_rightCartanIntertwiner_of_originalMultiplicity
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K U)
    (hδ : κ.comp iM = δ)
    (κᵣ : Representation ℂ R V) (μᵣ : Representation ℂ R X)
    (eκ : κ.Equiv ((κᵣ.comp rightProjection).comp e.symm.toMonoidHom))
    (eμ : μ.Equiv ((μᵣ.comp rightProjection).comp e.symm.toMonoidHom))
    (h : Nontrivial (CompactMultiplicity A K δ μ)) :
    ∃ f : IntertwiningMap (μᵣ.comp (Γ).subtype) (κᵣ.comp (Γ).subtype), f ≠ 0 := by
  letI := h
  let M := A.subgroupOf N
  let pᵣ := typeBRightCompactNormalizerProjection CR CL.proj
  let z := pᵣ.comp dN.toMonoidHom
  have hmap₀ : M.map dN.toMonoidHom = (w₀).ker := by
    dsimp only [M]
    rw [← hker]
    exact Subgroup.map_comap_eq_self_of_surjective dN.surjective _
  have hmap : M.map z = Dᵣ := by
    rw [show z = pᵣ.comp dN.toMonoidHom from rfl, ← Subgroup.map_map, hmap₀]
    exact typeBRightCompactNormalizerProjection_map_cartan CR CL.proj CL.surjective
  let source := μᵣ.comp (Nᵣ).subtype
  let target := κᵣ.comp (Nᵣ).subtype
  have hα : source.comp z = compactNormalizerTypeRestriction A K
      ((μᵣ.comp rightProjection).comp e.symm.toMonoidHom) := by
    apply MonoidHom.ext
    intro g
    exact congrArg (fun x : L × R ↦ μᵣ x.2) (hdN g)
  have hβ : target.comp z = compactNormalizerTypeRestriction A K
      ((κᵣ.comp rightProjection).comp e.symm.toMonoidHom) := by
    apply MonoidHom.ext
    intro g
    exact congrArg (fun x : L × R ↦ κᵣ x.2) (hdN g)
  let μ₀ := (μᵣ.comp rightProjection).comp e.symm.toMonoidHom
  let κ₀ := (κᵣ.comp rightProjection).comp e.symm.toMonoidHom
  let src := compactMultiplicityRepresentationCongr hδ eμ
  let tgt := compactMultiplicityRepresentation_targetEquivNormalizer A K δ κ μ₀ κ₀ hδ eκ
  let qRight := QuotientGroup.map M Dᵣ z ((Subgroup.map_le_iff_le_comap).mp hmap.le)
  have pullback : Representation.Equiv ((normalizerMultiplicityRepresentation Dᵣ source target).comp qRight)
      (normalizerMultiplicityRepresentation M
        (compactNormalizerTypeRestriction A K μ₀) (compactNormalizerTypeRestriction A K κ₀)) := by
    rw [← hα, ← hβ]
    exact normalizerMultiplicityEquiv_comp_of_map_eq M Dᵣ z hmap source target
  obtain ⟨f, hf⟩ := exists_ne (0 : CompactMultiplicity A K δ μ)
  let eN := src.trans (tgt.trans pullback.symm)
  let eH := normalizerMultiplicityEquivHom Dᵣ source target
  let fᵣ := eH (eN f)
  have hfᵣ : fᵣ ≠ 0 := by
    intro hz
    apply hf
    apply eN.injective
    apply eH.injective
    change fᵣ = eH (eN 0)
    simpa only [map_zero] using hz
  let c := typeBRightCompactNormalizerCartanEquiv CR
  let F₀ : IntertwiningMap (μᵣ.comp (Γ).subtype) (κᵣ.comp (Γ).subtype) :=
    ⟨fᵣ.toLinearMap, fun g ↦ by
      have hval : ((c.symm g).val : R) = (g : R) := by
        exact (typeBRightCompactNormalizerCartanEquiv_val CR (c.symm g)).symm.trans
          (congrArg Subtype.val (c.apply_symm_apply g))
      have hg := fᵣ.isIntertwining' (c.symm g)
      change fᵣ.toLinearMap.comp (μᵣ ((c.symm g).val : R)) =
        (κᵣ ((c.symm g).val : R)).comp fᵣ.toLinearMap at hg
      rwa [hval] at hg⟩
  refine ⟨F₀, fun hz ↦ hfᵣ ?_⟩
  apply IntertwiningMap.toLinearMap_injective
  change F₀.toLinearMap = 0
  rw [hz] <;> rfl

include hdN hker hu in
set_option backward.isDefEq.respectTransparency false in
/-- The right-factor two-row multiplicity in the first row gives the
corresponding inflated Weyl multiplicity of the original cover. -/
def typeB_originalSingleFactorMultiplicityEquiv
    (k : ℕ)
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K U)
    (hδ : κ.comp iM = δ)
    (κᵣ : Representation ℂ R V) (μᵣ : Representation ℂ R X)
    (eκ : κ.Equiv ((κᵣ.comp rightProjection).comp e.symm.toMonoidHom))
    (eμ : μ.Equiv ((μᵣ.comp rightProjection).comp e.symm.toMonoidHom))
    (eRight : Representation.Equiv ((normalizerMultiplicityRepresentation Dᵣ
      (μᵣ.comp (Nᵣ).subtype) (κᵣ.comp (Nᵣ).subtype)).comp (uᵣ).symm.toMonoidHom)
      (typeATwoRowFDRep n k).ρ) :
    Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ)
      ((typeATwoRowFDRep n k).ρ.comp (SemidirectProduct.rightHom.comp u.toMonoidHom)) := by
  let ρ := normalizerMultiplicityRepresentation Dᵣ
    (μᵣ.comp (Nᵣ).subtype) (κᵣ.comp (Nᵣ).subtype)
  let τ := (typeATwoRowFDRep n k).ρ
  have eRight' : Representation.Equiv ρ (τ.comp (uᵣ).toMonoidHom) := by
    refine Representation.Equiv.mk eRight.toLinearEquiv (fun g ↦ ?_)
    have h := eRight.isIntertwining' (uᵣ g)
    change eRight.toLinearMap.comp (ρ ((uᵣ).symm (uᵣ g))) =
      (τ (uᵣ g)).comp eRight.toLinearMap at h
    rwa [MulEquiv.symm_apply_apply] at h
  exact typeB_compactMultiplicityEquiv_of_originalNormalizerComparison
    A K CL CR e dN u hdN hker hu δ κ μ hδ (κᵣ.comp rightProjection)
    (μᵣ.comp rightProjection) eκ eμ (τ.comp SemidirectProduct.rightHom)
    (typeBRightCompactSingleFactorMultiplicityEquiv CR CL.proj CL.surjective μᵣ κᵣ τ eRight')

include hdN hker hu in
/-- A right-factor multiplicity of the two-row degree gives the
single-factor row of Table 6 for the prescribed inducing label. -/
theorem typeB_originalSingleFactorTableRow
    (label : TypeASpinLabel n) (k : ℕ) (hk : k ≤ (n + 1) / 2)
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (μ : Representation ℂ K U)
    (hδ : κ.comp iM = δ)
    (κᵣ : Representation ℂ R V) (μᵣ : Representation ℂ R X)
    (eκ : κ.Equiv ((κᵣ.comp rightProjection).comp e.symm.toMonoidHom))
    (eμ : μ.Equiv ((μᵣ.comp rightProjection).comp e.symm.toMonoidHom))
    (eRight : Representation.Equiv ((normalizerMultiplicityRepresentation Dᵣ
      (μᵣ.comp (Nᵣ).subtype) (κᵣ.comp (Nᵣ).subtype)).comp (uᵣ).symm.toMonoidHom)
      (typeATwoRowFDRep n k).ρ) :
    ∃ r : TypeBSpinTableSixRow n, r.inducingLabel = label ∧
      Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ) hδ) rowAction[r]) := by
  let r := TypeBSpinTableSixRow.singleFactor label ⟨k, by omega⟩
  refine ⟨r, rfl, ⟨?_⟩⟩
  exact typeB_originalSingleFactorMultiplicityEquiv A K CL CR e dN u hdN hker hu
    k δ κ μ hδ κᵣ μᵣ eκ eμ eRight

end SingleFactor

section ExteriorExhaustion

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

variable [TopologicalSpace L] [IsTopologicalGroup L]
  [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [ConnectedSpace R]
  [TopologicalSpace (CliffordAlgebra Qℝ)] [IsModuleTopology ℝ (CliffordAlgebra Qℝ)]

private local instance {G : Type*} [Group G] (ρ : FDRep ℂ G) : Module ℝ ρ :=
  Module.restrictScalars ℝ ℂ ρ
private local instance {G : Type*} [Group G] (ρ : FDRep ℂ G) : IsScalarTower ℝ ℂ ρ :=
  IsScalarTower.restrictScalars ℝ ℂ ρ

local notation "P₀" => Fin (n + 2)
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so P₀ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)
local notation "Uₗ" => ((Fin 2 ⊕ Fin (Fintype.card P₀ - 2)) ≃ P₀)
local notation "Uᵣ" => ((Fin 2 ⊕ Fin (dim - 2)) ≃ J)

private theorem exists_spinSign_of_square_eq_one (z : ℂ) (hz : z * z = 1) :
    ∃ b : Bool, spinSign b = z := by
  have h : z * z = (1 : ℂ) * 1 := by simpa using hz
  rcases mul_self_eq_mul_self_iff.mp h with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

include hdN hker hu in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
/-- The nontrivial left-factor branch of the petite dichotomy is
exhausted by the exterior rows of Table 6. The inducing label is chosen
from the inducing extension before the compact type is specified. -/
theorem exists_typeB_originalExteriorTableRow_for_inducing
    (hpL : IsCoveringMap (CL.proj : L → SO[P]))
    (hpR : IsCoveringMap (CR.proj : R → SO[J]))
    (ER : R ≃ₜ* spinGroup Qℝ)
    (hzER : (ER CR.z : CliffordAlgebra Qℝ) = -1)
    (hxER : ∀ r : R, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qℝ (ER r) : Module.End ℝ (J → ℝ)))
    (δ : Representation ℂ ↥(A ⊓ K) F) (κ : Representation ℂ K F) (hδ : κ.comp iM = δ)
    (κᵣ : FDRep ℂ R) [IsIrreducible κᵣ.ρ] (hgκ : CR.IsGenuine κᵣ.ρ)
    (hκ : Representation.Equiv (κ.comp e.toMonoidHom) (κᵣ.ρ.comp (MonoidHom.snd L R))) :
    let CL₀ := typeBPositiveCoordinateCover CL
    let hpL₀ := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI : ChartedSpace ↥Sₗ L := typeACoveredCompactChartedSpace CL₀ hpL₀
    letI : LieGroup Iₗ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
    letI : ChartedSpace ↥Sᵣ R := typeACoveredCompactChartedSpace CR hpR
    letI : LieGroup Iᵣ ∞ R := typeACoveredCompactLieGroup CR hpR
    let Zᵣ := fun e : Uᵣ ↦ rootCompactGenerator (I := Iᵣ)
      (typeACoveredCompactPlaneRotation CR hpR e) (typeACoveredCompactPlaneRotation_zero CR hpR e)
    ∀ (hκᵣ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance κᵣ.ρ),
      HasRepresentationLevelAtMost _ κᵣ.ρ hκᵣ Zᵣ (1 / 2) →
      ∃ label : TypeASpinLabel n,
        TypeBOriginalRightSpinLabel ER.toMulEquiv κᵣ.ρ label ∧
        ∀ (μ : FDRep ℂ K) (leftRep : FDRep ℂ L) (rightRep : FDRep ℂ R)
          (h₁ : IsSmoothFiniteRepresentation (I := Iₗ) inferInstance leftRep.ρ)
          (h₂ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance rightRep.ρ),
          IsIrreducible leftRep.ρ → IsIrreducible rightRep.ρ → leftRep.ρ CL.z = 1 →
          leftRep.ρ ≠ 1 → CR.IsGenuine rightRep.ρ →
          Representation.Equiv (μ.ρ.comp e.toMonoidHom) (Representation.tprod (leftRep.ρ.comp (MonoidHom.fst L R))
            (rightRep.ρ.comp (MonoidHom.snd L R))) →
          (∃ e : Uₗ, HasRepresentationLevelAtMost _ leftRep.ρ h₁
            (fun _ : Unit ↦ rootCompactGenerator (I := Iₗ)
              (typeACoveredCompactPlaneRotation CL₀ hpL₀ e)
              (typeACoveredCompactPlaneRotation_zero CL₀ hpL₀ e)) 1) →
          HasRepresentationLevelAtMost _ rightRep.ρ h₂ Zᵣ (1 / 2) →
          ∃ r : TypeBSpinTableSixRow n, r.inducingLabel = label ∧
            Nonempty (Representation.Equiv (compactMultiplicityRepresentation (μ := μ.ρ) hδ) rowAction[r]) := by
  intro CL₀ hpL₀
  letI : ChartedSpace ↥Sₗ L := typeACoveredCompactChartedSpace CL₀ hpL₀
  letI : LieGroup Iₗ ∞ L := typeACoveredCompactLieGroup CL₀ hpL₀
  letI : ChartedSpace ↥Sᵣ R := typeACoveredCompactChartedSpace CR hpR
  letI : LieGroup Iᵣ ∞ R := typeACoveredCompactLieGroup CR hpR
  intro Zᵣ hκᵣ hκhalf
  rcases Nat.even_or_odd (n + 1) with he | ho
  · have he' : Even dim := by simpa only [Fintype.card_fin] using he
    obtain ⟨γ, hγ, ⟨eκ⟩⟩ := typeBRightCompact_genuine_half_level_equiv_halfSpin
      CR hpR ER hzER hxER he' κᵣ.ρ hgκ hκᵣ hκhalf
    obtain ⟨sign, hsign⟩ := exists_spinSign_of_square_eq_one γ hγ
    rw [← hsign] at eκ
    let label : TypeASpinLabel n := ⟨sign, fun _ ↦ he⟩
    let f₀ := typeBRightEvenCliffordExteriorEquiv («J» := J) he'
    refine ⟨label, Or.inr ⟨he', ⟨eκ⟩⟩, ?_⟩
    intro μ leftRep rightRep h₁ h₂ hi₁ hi₂ hz hne hg eμ ⟨plane₀, hplane⟩ hhalf
    letI := hi₁
    letI := hi₂
    obtain ⟨k, _, hzero, hLeft⟩ := exists_typeBOriginalLeftFactor_row
      CL hpL inferInstance leftRep.ρ hz plane₀ 1 (by norm_num) h₁ (by simpa using hplane)
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h ↦ hne (hzero h))
    rcases hLeft with ⟨h, ⟨eLeft⟩⟩ | ⟨h, _, _, _⟩
    · have hdegree : k ≤ (n + 1) / 2 := by
        simp only [Fintype.card_lex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at h
        omega
      obtain ⟨ε, hε, ⟨eRight⟩⟩ := typeBRightCompact_genuine_half_level_equiv_halfSpin
        CR hpR ER hzER hxER he' rightRep.ρ hg h₂ hhalf
      obtain ⟨negative, hnegative⟩ := exists_spinSign_of_square_eq_one ε hε
      rw [← hnegative] at eRight
      exact typeB_originalEvenExteriorTableRow A K CL CR e dN u hdN hker hu ER.toMulEquiv hxER
        he f₀ label negative δ κ μ.ρ hδ (compactRightTargetEquiv e κ κᵣ.ρ _ hκ eκ)
        leftRep.ρ rightRep.ρ eμ k ⟨hk, hdegree⟩ eLeft eRight
    · have hcard : Fintype.card Pₗ = n + 2 := by
        simp only [Fintype.card_lex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
        omega
      obtain ⟨m, hm⟩ := he
      omega
  · have ho' : Odd dim := by simpa only [Fintype.card_fin] using ho
    obtain ⟨eκ⟩ := typeBRightCompact_genuine_half_level_equiv_spin
      CR hpR ER hzER hxER ho' κᵣ.ρ hgκ hκᵣ hκhalf
    let label : TypeASpinLabel n := ⟨false, fun h ↦ by cases h⟩
    let f₀ := typeBRightOddCliffordExteriorEquiv («J» := J) ho'
    refine ⟨label, Or.inl ⟨ho', rfl, ⟨eκ⟩⟩, ?_⟩
    intro μ leftRep rightRep h₁ h₂ hi₁ hi₂ hz hne hg eμ ⟨plane₀, hplane⟩ hhalf
    letI := hi₁
    letI := hi₂
    obtain ⟨k, _, hzero, hLeft⟩ := exists_typeBOriginalLeftFactor_row
      CL hpL inferInstance leftRep.ρ hz plane₀ 1 (by norm_num) h₁ (by simpa using hplane)
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h ↦ hne (hzero h))
    obtain ⟨eRight⟩ := typeBRightCompact_genuine_half_level_equiv_spin
      CR hpR ER hzER hxER ho' rightRep.ρ hg h₂ hhalf
    exact typeB_originalOddExteriorTableRow A K CL CR e dN u hdN hker hu ER.toMulEquiv hxER f₀
      ho label false δ κ μ.ρ hδ (compactRightTargetEquiv e κ κᵣ.ρ _ hκ eκ)
      leftRep.ρ rightRep.ρ eμ eRight k hk hLeft

end ExteriorExhaustion

end Langlands.RealCoveringGroups
