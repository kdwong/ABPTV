import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalEvenSpinNormalizerMultiplicities
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalGenuinePetiteCoreConverse
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalExteriorConverseBounds

noncomputable section

open Matrix Module Set Representation RealCoveringGroup LieAlgebra LieModule
open LieAlgebra.Orthogonal Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator BigOperators

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 25

attribute [local instance] tensorAddCommGroup directSumTensorAddCommGroup originalOddSubmoduleGroup
  LieRing.ofAssociativeRing
  isCartanSubalgebra_typeBDiagonalCartan isTriangularizable_typeBDiagonalCartan
open scoped SpecialOrthogonalCayley

attribute [local instance] originalGenuineConverseRealModule originalGenuineConverseScalarTower
  originalGenuineConverseTensorGroup originalEvenExteriorFinite

open DoubleCoverDifference

private theorem originalConverse_sign_parity_alternatives
    (k : ℕ) (hk : 0 < k) (ε γ : ℂ) (hε : ε * ε = 1) (hγ : γ * γ = 1) :
    (-1 : ℂ)^k * ε = γ ∨ (-1 : ℂ)^(k - 1) * ε = γ := by
  have hp : (-1 : ℂ)^k * (-1 : ℂ)^k = 1 := by rw [← mul_pow]; norm_num
  have hf : (γ - (-1 : ℂ)^k * ε) * (γ + (-1 : ℂ)^k * ε) = 0 := by
    calc
      _ = γ * γ - ((-1 : ℂ)^k * (-1 : ℂ)^k) * (ε * ε) := by ring
      _ = 0 := by rw [hγ, hp, hε]; ring
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h).symm
  · right
    have hneg : γ = -((-1 : ℂ)^k * ε) := eq_neg_iff_add_eq_zero.mpr h
    have hdegree : k = (k - 1) + 1 := by omega
    rw [hdegree, pow_succ] at hneg
    simpa only [mul_neg_one, neg_mul, neg_neg] using hneg.symm

section ExteriorSpinOccurrences

variable {n : ℕ}

variable {G E L R F V W : Type*}

variable [Group G]

variable [Group E]

variable [Group L]

variable [TopologicalSpace L]

variable [IsTopologicalGroup L]

variable [T2Space L]

variable [Group R]

variable [TopologicalSpace R]

variable [IsTopologicalGroup R]

variable [ConnectedSpace R]

variable [T2Space R]

variable [AddCommGroup F]

variable [Module ℂ F]

variable [FiniteDimensional ℂ F]

variable [AddCommGroup V]

variable [Module ℂ V]

variable [FiniteDimensional ℂ V]

variable [AddCommGroup W]

variable [Module ℂ W]

variable [FiniteDimensional ℂ W]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Nm" => orthogonalProductSplitNormalizer (Function.Embedding.inr : J ↪ T)
local notation "Qr" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))

local instance originalConverseOccurrencePositiveOrder : LinearOrder T :=
  inferInstanceAs (LinearOrder (Unit ⊕ₗ J))

variable [TopologicalSpace (CliffordAlgebra
  (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable [IsModuleTopology ℝ (CliffordAlgebra
  (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable (C : AlgebraicDoubleCover G E)

variable (A K : Subgroup G)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ (Fin (n + 1))) ℝ) L)

variable (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)

variable (hpR : IsCoveringMap (CR.proj : R → _))

local notation "Kt" => C.preimage K
local notation "At" => C.preimage A
local notation "N" => (Kt ⊓ Subgroup.normalizer (At : Set E) : Subgroup E)
local notation "D" => (At).subgroupOf N
local notation "Np" => (Nm).comap (CL.proj.prodMap CR.proj)
local notation "wp" => typeBSpinProductWeylAction CL CR

variable (e : L × R ≃* (C.preimage K))

variable (d : ((C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)) ≃* ((orthogonalProductSplitNormalizer (Function.Embedding.inr : Fin (n + 1) ↪ Unit ⊕ Fin (n + 1))).comap (CL.proj.prodMap CR.proj)))

variable (hd : ∀ g : ((C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)), (d g).val = e.symm ⟨g.val, g.property.1⟩)

variable (hker : ((typeBSpinProductWeylAction CL CR)).ker.comap d.toMonoidHom = ((C.preimage A).subgroupOf (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)))

variable (u : ((C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)) ⧸ ((C.preimage A).subgroupOf (C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)) ≃* SignedPermutation (Fin (n + 1)))

variable (hu : ∀ g : ((C.preimage K ⊓ Subgroup.normalizer (C.preimage A : Set E) : Subgroup E)), u (QuotientGroup.mk g) = (typeBSpinProductWeylAction CL CR) (d g))

variable (ER : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))

variable (hzER : (ER CR.z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)

variable (hxER : ∀ g, (CR.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER g) : Module.End ℝ ((Fin (n + 1)) → ℝ)))

variable (δ : Representation ℂ ↥(C.preimage A ⊓ C.preimage K) F)

variable (μR : Representation ℂ R F)

variable [IsIrreducible μR]

variable (hgR : CR.IsGenuine μR)

variable (hhalfR : HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2))

variable (μ₀ : Representation ℂ (C.preimage K) F)

variable (hμ₀ : μ₀ = typeBOriginalRightCompactPullback e μR)

variable (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : (C.preimage A) ⊓ (C.preimage K) ≤ (C.preimage K))) = δ)

include hd hker hu hzER hxER hgR hhalfR hμ₀ hδ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- Every native positive exterior or Hodge row with an actual right spin
row contains every original inducing type with the given canonical extension.
Both even inducing signs and the left middle boundary are included. -/
theorem typeBOriginalExteriorSpin_occurs
    (ρ : Representation ℂ L V) (σ : Representation ℂ R W)
    (hρ : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ)
    (hσ : HasTypeBOriginalRightSpinRow ER.toMulEquiv σ) :
    ∃ f : CompactMultiplicity (V := V ⊗[ℂ] W) At Kt δ ((Representation.tprod (ρ.comp (MonoidHom.fst L R)) (σ.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom),
      f ≠ 0 := by
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨hsR, hbR⟩ := hhalfR
  have target {X : Type} [AddCommGroup X] [Module ℂ X]
      (spinRep : Representation ℂ R X) (spinEquiv : Representation.Equiv μR spinRep) :
      Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e spinRep) :=
    Representation.Equiv.mk spinEquiv.toLinearEquiv fun k ↦ by
      rw [hμ₀]
      exact spinEquiv.toIntertwiningMap.isIntertwining' (e.symm k).2
  obtain ⟨k, hk, hleft⟩ := hρ
  rcases Nat.even_or_odd (n + 1) with he | ho
  · have he' : Even (Fintype.card J) := by simpa using he
    obtain ⟨ε, hε, ⟨B⟩⟩ := hσ.2 he'
    obtain ⟨γ, hγ, ⟨TR⟩⟩ := typeBRightCompact_genuine_half_level_equiv_halfSpin
      CR hpR ER hzER hxER he' μR hgR hsR hbR
    let T₀ := target _ TR
    rcases hleft with ⟨hsmall, ⟨Aρ⟩⟩ | ⟨hmiddle, a, ha, ⟨Aρ⟩⟩
    · have hk' : 2 * k ≤ Fintype.card J := by
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hsmall ⊢
        omega
      have hp := originalConverse_sign_parity_alternatives k hk ε γ hε hγ
      have hf := typeBOriginalEvenExterior_occurs C A K CL CR e d hd hker u hu
        ER.toMulEquiv hxER he' δ μ₀ hδ γ T₀ ε hε k hk hk' hp
      exact typeBOriginalOccurrence_of_compact_equiv
        (typeBOriginalExternalTensorEquiv e Aρ B) (Subgroup.inclusion inf_le_right) δ hf
    · obtain ⟨r, hr⟩ := he
      simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hmiddle
      omega
  · have ho' : Odd (Fintype.card J) := by simpa using ho
    obtain ⟨B⟩ := hσ.1 ho'
    obtain ⟨TR⟩ := typeBRightCompact_genuine_half_level_equiv_spin
      CR hpR ER hzER hxER ho' μR hgR hsR hbR
    let T₀ := target _ TR
    rcases hleft with ⟨hsmall, ⟨Aρ⟩⟩ | ⟨hmiddle, a, ha, ⟨Aρ⟩⟩
    · have hk' : 2 * k < Fintype.card J := by
        obtain ⟨r, hr⟩ := ho
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hsmall ⊢
        omega
      have hf := typeBOriginalOddExterior_occurs C A K CL CR e d hd hker u hu
        ER.toMulEquiv hxER ho' δ μ₀ hδ T₀ k hk hk'
      exact typeBOriginalOccurrence_of_compact_equiv
        (typeBOriginalExternalTensorEquiv e Aρ B) (Subgroup.inclusion inf_le_right) δ hf
    · let m := k - 1
      have hdegree : m + 1 = k := by dsimp [m]; omega
      have hn : Fintype.card J = 2 * m + 1 := by
        simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_fin] at hmiddle ⊢
        omega
      simp only [Fintype.card_fin] at hn
      have ha' : a * a = (-1 : ℂ)^(m + 1) := by simpa only [hdegree] using ha
      have hf := typeBOriginalOddMiddle_occurs C A K CL CR e d hd hker u hu
        ER.toMulEquiv hxER ho' δ μ₀ hδ T₀ m (by simpa using hn) a ha'
      have hleftDegree : 2 * (m + 1) = Fintype.card (Unit ⊕ₗ J) := by
        have hcard : Fintype.card (Unit ⊕ₗ J) = 1 + Fintype.card J := by simp
        rw [hcard]
        simp only [Fintype.card_fin]
        omega
      let degreeEquivalence (i : {l : ℕ // 2 * l = Fintype.card (Unit ⊕ₗ J)}) :=
        Representation.Equiv
          ((Representation.tprod (ρ.comp (MonoidHom.fst L R))
            (σ.comp (MonoidHom.snd L R))).comp e.symm.toMonoidHom)
          (typeBOriginalMiddleProductCompact CL e
            ((typeBRightOddCliffordExteriorEquiv («J» := J) ho').toAlgHom.toMonoidHom.comp
              (typeBRightComplexCliffordHom ER.toMulEquiv)) i.val i.property a)
      have E₀ : degreeEquivalence ⟨k, hmiddle⟩ := by
        refine Representation.Equiv.mk
          (TensorProduct.congr Aρ.toLinearEquiv B.toLinearEquiv) fun g ↦ ?_
        apply TensorProduct.ext'
        intro v w
        have hA := Aρ.toIntertwiningMap.isIntertwining _ _ (e.symm g).1 v
        have hB := B.toIntertwiningMap.isIntertwining _ _ (e.symm g).2 w
        change Aρ (ρ (e.symm g).1 v) ⊗ₜ[ℂ] B (σ (e.symm g).2 w) = _
        exact congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] y) hA hB
      have hindices : (⟨m + 1, hleftDegree⟩ : {l : ℕ // 2 * l = Fintype.card (Unit ⊕ₗ J)}) =
          ⟨k, hmiddle⟩ := Subtype.ext hdegree
      have Eρσ : degreeEquivalence ⟨m + 1, hleftDegree⟩ :=
        (congrArg degreeEquivalence hindices.symm).mp E₀
      exact typeBOriginalOccurrence_of_compact_equiv
        (V := V ⊗[ℂ] W)
        (V' := ↥(compactMiddleExteriorEigenspace («J» := Unit ⊕ₗ J)
          (m + 1) hleftDegree a).toSubmodule ⊗[ℂ]
          ExteriorAlgebra ℂ (Fin (Fintype.card J / 2) → ℂ))
        Eρσ (Subgroup.inclusion inf_le_right) δ hf

end ExteriorSpinOccurrences

section OriginalConverseApplication

variable {n : ℕ}

variable {EG HG EK HK EA HA G E L R : Type*}

variable [NormedAddCommGroup EG]

variable [NormedSpace ℝ EG]

variable [CompleteSpace EG]

variable [FiniteDimensional ℝ EG]

variable [TopologicalSpace HG]

variable {IG : ModelWithCorners ℝ EG HG}

variable [Group G]

variable [TopologicalSpace G]

variable [ChartedSpace HG G]

variable [LieGroup IG ∞ G]

variable [BoundarylessManifold IG G]

variable [T2Space G]

variable [Group E]

variable [TopologicalSpace E]

variable [IsTopologicalGroup E]

variable [T2Space E]

variable [NormedAddCommGroup EK]

variable [NormedSpace ℝ EK]

variable [FiniteDimensional ℝ EK]

variable [TopologicalSpace HK]

variable {IK : ModelWithCorners ℝ EK HK}

variable [NormedAddCommGroup EA]

variable [NormedSpace ℝ EA]

variable [CompleteSpace EA]

variable [TopologicalSpace HA]

variable {IA : ModelWithCorners ℝ EA HA}

variable [Group L]

variable [TopologicalSpace L]

variable [IsTopologicalGroup L]

variable [ConnectedSpace L]

variable [T2Space L]

variable [Group R]

variable [TopologicalSpace R]

variable [IsTopologicalGroup R]

variable [ConnectedSpace R]

variable [T2Space R]

local notation "J" => Fin (n + 1)
local notation "T" => Unit ⊕ J
local notation "Mat" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "VL" => Unit ⊕ Fin (Fintype.card J - 2)
local notation "VR" => Fin (Fintype.card J - 2)
local notation "𝔤" => GroupLieAlgebra IG G
local notation "Ds" => (diagonalSignsToSpecialOrthogonal («ι» := J)).range
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

local instance originalConverseApplicationTangentFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ EG)
local instance originalConverseApplicationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance (priority := 2000) originalConverseApplicationMatrixTopology : TopologicalSpace Mat :=
  let N : NormedAddCommGroup Mat := inferInstance
  N.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

variable (C : AlgebraicDoubleCover G E)

variable (θ : MulAut G)

variable (hs : ContMDiff IG IG ∞ θ)

variable (hi : ContMDiff IG IG ∞ θ.symm)

variable (B : Subgroup G)

local notation "A₀" => borelThetaIntersection θ B
local notation "K₀" => cartanFixedSubgroup θ
local notation "M₀" => compactCartanIntersection θ B
local notation "K̃" => C.preimage K₀
local notation "M̃" => C.preimage M₀
local notation "Ñ" => (K̃ ⊓ Subgroup.normalizer (C.preimage A₀ : Set E) : Subgroup E)
local notation "D̃" => (C.preimage A₀).subgroupOf Ñ

variable [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]

variable [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]

variable [BoundarylessManifold IK (C.preimage (cartanFixedSubgroup θ))]

variable [CompactSpace (C.preimage (cartanFixedSubgroup θ))]

variable [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]

variable [ChartedSpace HA (borelThetaIntersection θ B)]

variable [LieGroup IA ∞ (borelThetaIntersection θ B)]

variable [IsKilling ℝ (GroupLieAlgebra IG G)]

variable [IsKilling ℝ (typeB (Fin (n + 1)) ℝ)]

variable (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))

variable [a.IsCartanSubalgebra]

variable [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]

variable (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (GroupLieAlgebra IG G))

variable (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))

variable (hR : IsNormalizedRootFamily (IG := IG) («IK» := IK) («IA» := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hi a φ rot)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)

variable (hpL : IsCoveringMap (CL.proj : L → _))

variable (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)

variable (hpR : IsCoveringMap (CR.proj : R → _))

variable (e : L × R ≃ₜ* (C.preimage (cartanFixedSubgroup θ)))

local notation "Pc" => ↥(fiberProduct (G := ↥Ds)
  (doubleCoverPullback (H := ↥Ds) CL
    ((specialOrthogonalFixExtraLine («J» := J)).comp (Ds).subtype))
  (preimageCover CR Ds))

variable (m : (C.preimage (compactCartanIntersection θ B)) ≃*
  ↥(fiberProduct
    (G := ↥(diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range)
    (doubleCoverPullback
      (H := ↥(diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range) CL
      ((specialOrthogonalFixExtraLine («J» := Fin (n + 1))).comp
      (diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range.subtype))
    (preimageCover CR (diagonalSignsToSpecialOrthogonal («ι» := Fin (n + 1))).range)))

variable (hm : ∀ y : C.preimage (compactCartanIntersection θ B),
  ((m y).val.1.val.2, (m y).val.2.val) = e.symm (coveredCartanInclusion hR y))

variable (hmz : m (preimageCover C (compactCartanIntersection θ B)).z =
  typeBSpinCartanDiagonal CL CR)

variable (α₀ : a.root)

variable (hms : m (prescribedRootElements hR α₀) = typeBSpinCartanShort CL CR)


variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]

variable (ER : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))

variable (hzER : (ER CR.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)

variable (hxER : ∀ r, (CR.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (ER r) : Module.End ℝ (Fin (n + 1) → ℝ)))


include hR hpL hpR hm hmz hms hzER hxER in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8500000 in
/-- The full original converse: every permitted right two-row type, every
native positive exterior type, and both middle-Hodge types with a right
spin row are genuine irreducible smooth petite original compact types.
Every stated original inducing occurrence is nonzero, and every allowed
two-row degree is realised. All original normalized roots are retained.

-/
theorem exists_typeBOriginalGenuinePetite_converse_of_matrix_coordinates
    (hn : 1 ≤ n) (hp : IsCoveringMap (C.proj : E → G))
    (hproj : ContMDiff IK IG ∞ (C.proj.comp (K̃).subtype))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤))
    (F : G →* Matˣ) (hF : ContMDiff IG 𝓘(ℝ, Mat) ∞ F)
    (d₀ : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd₀ : ∀ X, matrixGroupLieDifferential F hF X = (d₀ X : Mat))
    (hθd : ∀ X, (d₀ (mulAutDifferential θ hs hi X) : Mat) = -(d₀ X : Mat)ᵀ)
    (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ X : a, (d₀ (X : 𝔤) : Mat) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))
        (orthogonalProductSplitDiagonal Function.Embedding.inr (x X))ᵀ 0)
    (u₀ : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB J ℝ)).root)
    (hu₀ : ∀ (α : a.root) (X : a), α.1 X = (u₀ α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (c : K₀ →* (Matrix.specialOrthogonalGroup T ℝ × Matrix.specialOrthogonalGroup J ℝ))
    (hblock : ∀ k : K₀, (F k.val : Mat) = orthogonalProductBlockMatrix (c k))
    (he : ∀ k : L × R, c ((preimageCover C K₀).proj (e k)) = (CL.proj k.1, CR.proj k.2))
    (hA : ∀ g : G, g ∈ A₀ ↔
      (F g : Mat) ∈ orthogonalSplitCartanMatrices (Function.Embedding.inr : J ↪ T))
    (hdir : ∀ t : J → ℝ, ∃ g : A₀,
      (F g.val : Mat).toBlocks₁₂ = orthogonalProductSplitDiagonal Function.Embedding.inr t) :
    ∀ (δ : FDRep ℂ M̃) (hps : IsPseudosphericalMType hR δ.ρ)
      (hgδ : (preimageCover C M₀).IsGenuine δ.ρ),
      ∃ (δR : Representation ℂ (CR.preimage Ds) δ)
        (hiδR : IsIrreducible δR) (hgδR : (preimageCover CR Ds).IsGenuine δR),
        δR.comp ((typeBSpinCartanRight CL CR).comp m.toMonoidHom) = δ.ρ ∧
        ∃ μR : Representation ℂ R δ,
          μR.comp (CR.preimage Ds).subtype = δR ∧ CR.IsGenuine μR ∧ IsIrreducible μR ∧
          HasTypeBRightCompactPlaneLevel CR hpR μR (1 / 2) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2), ∃ ν : FDRep ℂ R,
            IsTypeBRightCompactPetite CR hpR ν.ρ ∧
            HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ) ∧
          (∀ (k : ℕ) (hk : k ≤ (n + 1) / 2) (ν : FDRep ℂ R)
            (hν : IsTypeBRightCompactPetite CR hpR ν.ρ)
            (a : HasTypeBRightCompactTwoRowRestriction CR μR k ν.ρ),
            let μ := typeBOriginalRightCompactPullback e.toMulEquiv ν.ρ
            IsIrreducible μ ∧ (preimageCover C K₀).IsGenuine μ ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
                HasRepresentationLevelAtMost (I := IK) inferInstance μ hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap (μ.comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0) ∧
          (∀ (ρ : FDRep ℂ L) (σ : FDRep ℂ R)
            (hρ : HasTypeBOriginalNontrivialLeftExteriorRow CL ρ.ρ)
            (hσ : HasTypeBOriginalRightSpinRow ER.toMulEquiv σ.ρ),
            let μ := (Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R)) (σ.ρ.comp (MonoidHom.snd L R))).comp e.symm.toMulEquiv.toMonoidHom
            IsIrreducible μ ∧ (preimageCover C K₀).IsGenuine μ ∧
              ∃ hsμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ,
                HasRepresentationLevelAtMost (I := IK) inferInstance μ hsμ
                  (compactRootVectors hR) 2 ∧
                ∃ f : IntertwiningMap (μ.comp (coveredCartanInclusion hR)) δ.ρ, f ≠ 0) := by
  letI : CompactSpace (L × R) :=
    Function.Surjective.compactSpace e.symm.continuous_toFun e.symm.surjective
  letI : CompactSpace L := Function.Surjective.compactSpace continuous_fst
    (fun l ↦ ⟨(l, (1 : R)), rfl⟩)
  letI : CompactSpace R := Function.Surjective.compactSpace continuous_snd
    (fun r ↦ ⟨((1 : L), r), rfl⟩)
  have hcases := typeBOriginalInducing_projected_root_cases
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (CR := CR) (e := e)
    hn ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  have hrot (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IK ∞ (rot α) :=
    (hR.2.2.2.2.2 α).2.1.1
  have hrot0 (α : a.root) : rot α 0 = 1 := (hR.2.2.2.2.2 α).2.1.2.1
  have hrootVectors : compactRootVectors hR =
      (fun i : a.root ↦ rootCompactGenerator (rot i) (hrot0 i)) := rfl
  have hcentral : e (CL.z, CR.z) = (preimageCover C K₀).z := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have H := hm (preimageCover C M₀).z
    rw [hmz] at H
    exact H
  obtain ⟨d, u, m', hd, hker, hu, hm'⟩ :=
    exists_typeBOriginalCoveredCartanNormalizerComparison_general CL CR C A₀ K₀ F hA hdir c
      e.toMulEquiv hblock he
  obtain ⟨Ξ, label, H⟩ := exists_typeBOriginalInducingExtensionLabels_of_matrix_coordinates
    (C := C) (θ := θ) (hs := hs) (hi := hi) (B := B) (a := a) (φ := φ) (rot := rot)
    (hR := hR) (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
    (m := m) (hm := hm) (hmz := hmz) (α₀ := α₀) (hms := hms)
    (ER := ER) (hzER := hzER) (hxER := hxER)
    hn hp hproj ha F hF d₀ hd₀ hθd x hx u₀ hu₀ c hblock he
  intro δ hps hgδ
  letI : IsIrreducible δ.ρ := hps.1
  obtain ⟨δR, hiδR, hgδR, μR, hsR, hδR, hresR, hgR, hiR, hhalfR,
    hweightR, hoddR, hevenR, hcanonicalR⟩ := H δ hps hgδ
  letI : IsIrreducible δR := hiδR
  letI : IsIrreducible μR := hiR
  letI : IsIrreducible (μR.comp (CR.preimage Ds).subtype) := hresR.symm ▸ hiδR
  let μ₀ := typeBOriginalRightCompactPullback e.toMulEquiv μR
  obtain ⟨hs₀, hres, hg₀, hi₀, hhalf₀, hunique₀⟩ := hcanonicalR
  let Tμ : Representation.Equiv μ₀ (typeBOriginalRightCompactPullback e.toMulEquiv μR) :=
    Representation.Equiv.refl μ₀
  refine ⟨δR, hiδR, hgδR, hδR, μR, hresR, hgR, hiR, hhalfR, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨ν, hν, aν⟩ := exists_typeBRightCompactTwoRow_petite
      CR hpR ER hzER hxER hn μR hgR hhalfR k hk
    exact ⟨FDRep.of ν, hν, aν⟩
  · intro k hk ν hν aν μ
    obtain ⟨hiμ, hgμ, hsμ, hlevelμ⟩ := typeBOriginalRightPetite_converse_properties
      (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
      (rot := rot) (hrot := hrot) (hrot0 := hrot0) (hcases := hcases)
      (z := (preimageCover C K₀).z) (hz := hcentral) ν.ρ hν
    have hocc := typeBOriginalRightTwoRow_occurs C A₀ K₀ CL CR e.toMulEquiv d hd hker u hu
      δ.ρ μ₀ hres μR Tμ k hk ν.ρ aν
    exact ⟨hiμ, fun v ↦ LinearMap.congr_fun hgμ v, hsμ,
      by rw [hrootVectors]; exact hlevelμ, hocc⟩
  · intro ρ σ hρ hσ μ
    obtain ⟨hiμ, hgμ, hsμ, hlevelμ⟩ := typeBOriginalExteriorSpin_converse_properties
      (CL := CL) (hpL := hpL) (CR := CR) (hpR := hpR) (e := e)
      (rot := rot) (hrot := hrot) (hrot0 := hrot0) (hcases := hcases)
      (z := (preimageCover C K₀).z) (hz := hcentral)
      (ER := ER) (hzER := hzER) (hxER := hxER) ρ.ρ σ.ρ hρ hσ
    have hocc := typeBOriginalExteriorSpin_occurs
      (C := C) (A := A₀) (K := K₀) (CL := CL) (CR := CR) (hpR := hpR)
      (e := e.toMulEquiv) (d := d) (hd := hd) (hker := hker) (u := u) (hu := hu)
      (ER := ER) (hzER := hzER) (hxER := hxER)
      (δ := δ.ρ) (μR := μR) (hgR := hgR) (hhalfR := hhalfR)
      (μ₀ := μ₀) (hμ₀ := rfl) (hδ := hres) ρ.ρ σ.ρ hρ hσ
    exact ⟨hiμ, fun v ↦ LinearMap.congr_fun hgμ v, hsμ,
      by rw [hrootVectors]; exact hlevelμ, hocc⟩

end OriginalConverseApplication

end Langlands.RealCoveringGroups
