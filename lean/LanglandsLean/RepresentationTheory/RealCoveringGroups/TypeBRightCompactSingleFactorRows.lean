import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactSingleFactorClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizerMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteSpinSigns
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityDuality

/-!
# Highest weights and full Weyl multiplicities on the actual right cover

The Cartan sign is specified by the actual central product of consecutive
half rotations. In even dimension its change with degree is the parity
change in `typeAPetiteLastNegative`; in odd dimension there is one sign.
All coordinate, normalizer, and multiplicity constructions use the given
orthogonal cover. No extension to an ambient special linear cover is used.

Full draft, unverified. See right-single-factor-rows-proof.md.
-/

noncomputable section

open CategoryTheory LieAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct MonoidAlgebra Matrix.Norms.Operator BigOperators

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {n : ℕ} {R F V : Type*}
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [ConnectedSpace R]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V]

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "P" => Fin r
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "N" => typeBRightCompactNormalizer C
local notation "D" => (typeBRightCompactNormalizerPermutation C).ker
local notation "w" => typeBRightCompactWeylEquiv C
local notation "Γ" => C.preimage Dₛ
local notation "CΓ" => preimageCover C Dₛ
local notation "γ" => typeACoveredCompactPlaneRotation C hp

local instance rightRowsRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

/-- Consecutive ordered planes and paired differential coordinates on the
actual right cover, with a fixed positive-root order. -/
structure TypeBRightCompactRowCoordinates where
  e : P → U
  he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false)
  he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true)
  opp : J → J
  ho : Function.Involutive opp
  p : P ↪ J
  h : J → ℝ
  d :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    (ℂ ⊗[ℝ] GroupLieAlgebra Iᵣ R) ≃ₗ⁅ℂ⁆
      skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
  hfix : (∃ x, opp x = x) → 2 * r + 1 = n + 1
  hneg : ∀ j, h (opp j) = -h j
  hinj : Function.Injective h
  hpos : ∀ i, 0 < h (p i)
  hsurj : ∀ j, 0 < h j → ∃ i, p i = j
  hanti : StrictAnti (h ∘ p)
  hd :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ i, d (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iᵣ) (γ (e i))
      (typeACoveredCompactPlaneRotation_zero C hp (e i))) =
        orthogonalPairingRootVector opp ho (p i) (p i)

/-- The actual cover has paired coordinates for its consecutive planes. -/
theorem exists_typeBRightCompactRowCoordinates :
    Nonempty (TypeBRightCompactRowCoordinates C hp) := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  have hdifferent (i : P) : typeAConsecutivePlaneEmbedding n (i, false) ≠
      typeAConsecutivePlaneEmbedding n (i, true) := fun H ↦
    Bool.noConfusion (congrArg Prod.snd ((typeAConsecutivePlaneEmbedding n).injective H))
  choose e he₀ he₁ using fun i : P ↦ exists_typeA_planeIndexEquiv
    (typeAConsecutivePlaneEmbedding n (i, false))
    (typeAConsecutivePlaneEmbedding n (i, true)) (hdifferent i)
  obtain ⟨opp, ho, p, h, d, hfix, hneg, hinj, hpos, hsurj, hanti, hd⟩ :=
    exists_typeACoveredCompact_paired_differential C hp e he₀ he₁
  exact ⟨⟨e, he₀, he₁, opp, ho, p, h, d, hfix, hneg, hinj, hpos, hsurj, hanti, hd⟩⟩

/-- The determinant-one diagonal sign subgroup is abelian. -/
@[instance_reducible] def typeBRightDiagonalSignCommGroup : CommGroup Dₛ where
  mul_comm x y := by
    apply Subtype.ext
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    change (x : Matrix.specialOrthogonalGroup J ℝ) * y = y * x
    rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm a b]

/-- A row highest weight is the paired highest weight with magnitudes
three halves in the first k positions and one half thereafter, with the
last-coordinate sign fixed by the inducing sign and the parity of k. -/
def HasTypeBRightCompactRowHighestWeight
    (Ξ : TypeBRightCompactRowCoordinates C hp) (b : TypeASpinLabel n)
    (k : ℕ) (ρ : Representation ℂ R V) : Prop :=
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  ∃ hρ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance ρ,
    HasPairedCompactHighestWeight Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d inferInstance ρ hρ
      (fun i ↦ (typeAGenuinePetiteDoubledWeight r k (typeAPetiteLastNegative b k) i : ℂ) / 2)

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))

include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The genuine Cartan classes on the actual right cover have the spin
labels determined by the actual product of consecutive half rotations. -/
theorem exists_typeBRightCompactCartanClassLabels
    (Ξ : TypeBRightCompactRowCoordinates C hp) :
    ∃ (label : GenuineFiniteCartanClasses CΓ ≃ TypeASpinLabel n)
      (c : Even (n + 1) → Subgroup.center Γ),
      (∀ H, (c H).val.val =
        ((Finset.univ : Finset P).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod) ∧
      ∀ (δ : FDRep ℂ Γ) (hi : IsIrreducible δ.ρ) (hg : (CΓ).IsGenuine δ.ρ)
        (H : Even (n + 1)) (v : δ),
        δ.ρ (c H).val v = ((-Complex.I) ^ r *
          (if (label (Quotient.mk _ ⟨δ, hi, hg⟩)).val then -1 else 1)) • v := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  letI := typeBRightDiagonalSignCommGroup (n := n)
  letI : Finite Γ := finite_typeBRightCompactCartan C
  let Z := Subgroup.center Γ
  letI : CommGroup Z := Group.commGroupOfCenterEqTop Subgroup.center_eq_top
  let z : Z := ⟨(CΓ).z, z_mem_center CΓ⟩
  let F₀ := genuineFiniteCartanClassCentralCharacter CΓ
  have hfull : ∀ u : U, γ u (2 * Real.pi) = C.z :=
    typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx
  have hz₂ : z ^ 2 = 1 := by
    apply Subtype.ext
    change (CΓ).z ^ 2 = 1
    rw [pow_two, (CΓ).z_mul_z]
  have hzne : z ≠ 1 := fun H ↦ (CΓ).z_ne_one (congrArg Subtype.val H)
  by_cases hEven : Even (n + 1)
  · have hpair : 2 * r = n + 1 := by obtain ⟨m, hm⟩ := hEven; omega
    obtain ⟨c, hcprod, hcproj, hcsq, hZ₀⟩ :=
      typeA_even_coveredCartan_center C hp hfull Ξ.e Ξ.he₀ Ξ.he₁ hpair
    have hcsq' : c ^ 2 = z ^ r := Subtype.ext hcsq
    have hc₁ : c ≠ 1 := by
      intro H
      rw [H] at hcproj
      have ht := congrArg (fun x : Matrix J J ℝ ↦ x (Fin.last n) (Fin.last n)) hcproj
      norm_num at ht
    have hcz : c ≠ z := by
      intro H
      rw [H] at hcproj
      change (C.proj C.z).val = (-1 : Matrix J J ℝ) at hcproj
      rw [C.proj_z] at hcproj
      have ht := congrArg (fun x : Matrix J J ℝ ↦ x (Fin.last n) (Fin.last n)) hcproj
      norm_num at ht
    have hZ (x : Z) : x = 1 ∨ x = z ∨ x = c ∨ x = z * c := by
      rcases hZ₀ x with H | H | H | H
      · exact Or.inl (Subtype.ext H)
      · exact Or.inr (Or.inl (Subtype.ext H))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext H)))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext H)))
    have hchar (b : Bool) := typeA_existsUnique_even_genuine_central_character
      z c r hz₂ hzne hc₁ hcz hcsq' hZ b
    let η (b : Bool) : GenuineFiniteCartanCharacters CΓ :=
      ⟨(hchar b).exists.choose, (hchar b).exists.choose_spec.1⟩
    have hη (b : Bool) : ((η b).val c : ℂ) =
        (-Complex.I) ^ r * (if b then -1 else 1) := (hchar b).exists.choose_spec.2
    have hηi : Function.Injective η := by
      intro b t H
      have h := congrArg (fun χ : GenuineFiniteCartanCharacters CΓ ↦ (χ.val c : ℂ)) H
      rw [hη, hη, mul_right_inj' (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))] at h
      cases b <;> cases t <;> first | rfl | norm_num at h
    have hηs : Function.Surjective η := by
      intro χ
      obtain ⟨b, hb⟩ := typeA_genuine_central_character_even_value z c r hcsq' χ.val χ.property
      exact ⟨b, Subtype.ext ((hchar b).unique ⟨(η b).property, hη b⟩ ⟨χ.property, hb⟩)⟩
    let p : Bool ≃ TypeASpinLabel n :=
      ⟨fun b ↦ ⟨b, fun _ ↦ hEven⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let B := Equiv.ofBijective η ⟨hηi, hηs⟩
    refine ⟨F₀.trans (B.symm.trans p), fun _ ↦ c, fun _ ↦ hcprod, ?_⟩
    intro δ hi hg _ v
    let x : GenuineFiniteCartanClasses CΓ := Quotient.mk _ ⟨δ, hi, hg⟩
    have heq : η (B.symm (F₀ x)) = F₀ x := B.apply_symm_apply _
    have hv := genuineFiniteCartanClassCentralCharacter_spec CΓ δ hi hg c v
    change δ.ρ c.val v = ((-Complex.I) ^ r * (if B.symm (F₀ x) then -1 else 1)) • v
    change δ.ρ c.val v = ((F₀ x).val c : ℂ) • v at hv
    rw [← heq, hη] at hv
    exact hv
  · have hOdd : Odd (n + 1) := Nat.not_even_iff_odd.mp hEven
    have hZ (x : Z) : x = 1 ∨ x = z := by
      rcases typeA_odd_coveredCartan_center C hp hfull hOdd x with H | H
      · exact Or.inl (Subtype.ext H)
      · exact Or.inr (Subtype.ext H)
    obtain ⟨χ, hχ, huniq⟩ := typeA_existsUnique_odd_genuine_central_character z hz₂ hzne hZ
    let p : GenuineFiniteCartanCharacters CΓ ≃ TypeASpinLabel n :=
      { toFun := fun _ ↦ ⟨false, by simp⟩
        invFun := fun _ ↦ ⟨χ, hχ⟩
        left_inv := fun x ↦ Subtype.ext (huniq x.val x.property).symm
        right_inv := fun ⟨b, hb⟩ ↦ Subtype.ext (by cases b <;> simp_all) }
    exact ⟨F₀.trans p, fun H ↦ (hEven H).elim, fun H ↦ (hEven H).elim,
      fun _ _ _ H ↦ (hEven H).elim⟩

include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The actual Cartan phase fixes the highest weight of every permitted
two-row compact representation, with its degree-dependent last sign. -/
theorem typeBRightCompactTwoRow_highestWeights
    [Nontrivial F] (hn : 1 ≤ n) (Ξ : TypeBRightCompactRowCoordinates C hp)
    (μ₀ : Representation ℂ R F) (hg₀ : C.IsGenuine μ₀)
    (hhalf : HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2))
    (b : TypeASpinLabel n)
    (hc : Even (n + 1) → ∀ v : F,
      μ₀ ((Finset.univ : Finset P).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod v =
        ((-Complex.I) ^ r * (if b.val then -1 else 1)) • v)
    (k : ℕ) (hk : k ≤ r) (ρ : Representation ℂ R V)
    (hρ : IsTypeBRightCompactPetite C hp ρ)
    (a : HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ) :
    HasTypeBRightCompactRowHighestWeight C hp Ξ b 0 μ₀ ∧
      HasTypeBRightCompactRowHighestWeight C hp Ξ b k ρ := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨hs₀, hlevel₀⟩ := hhalf
  obtain ⟨hsρ, hlevelρ⟩ := hρ.2.2
  have hlevelρ₂ := hlevelρ.mono (show (3 / 2 : ℝ) ≤ 2 by norm_num)
  have hfull : ∀ u : U, γ u (2 * Real.pi) = C.z :=
    typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx
  have hA (i : P) : μ₀ (γ (Ξ.e i) Real.pi) * μ₀ (γ (Ξ.e i) Real.pi) = -1 := by
    rw [← map_mul, ← typeACoveredCompactPlaneRotation_add C hp (Ξ.e i) Real.pi Real.pi,
      ← two_mul, hfull]
    exact LinearMap.ext hg₀
  have hlast (l : ℕ) (H : typeAPetiteLastNegative b l = true) (j : J) : Ξ.opp j ≠ j := by
    intro hj
    have hfix := Ξ.hfix ⟨j, hj⟩
    have hnot : ¬ Even (n + 1) := by rintro ⟨m, hm⟩; omega
    simp [typeAPetiteLastNegative, hnot] at H
  let weight (l : ℕ) (i : P) :=
    (typeAGenuinePetiteDoubledWeight r l (typeAPetiteLastNegative b l) i : ℂ) / 2
  obtain ⟨x₀, hx₀, hsign₀⟩ := exists_typeA_spin_signs_on_covered_planes C hp Ξ.e Ξ.he₀ Ξ.he₁
    hfull hn μ₀ hg₀ b hc 0 (Nat.zero_le _)
  have H₀ := typeAGenuinePetite_spin_highestWeight_of_pseudospherical Ξ.p Ξ.opp Ξ.ho Ξ.h
    Ξ.hneg Ξ.hinj Ξ.hpos Ξ.hsurj Ξ.hanti (typeAPetiteLastNegative b 0) (hlast 0)
    Ξ.d inferInstance μ₀ hs₀ (fun i t ↦ γ (Ξ.e i) t)
    (fun i ↦ contMDiff_typeACoveredCompactPlaneRotation C hp (Ξ.e i))
    (fun i ↦ typeACoveredCompactPlaneRotation_zero C hp (Ξ.e i))
    (fun i ↦ typeACoveredCompactPlaneRotation_add C hp (Ξ.e i))
    (fun i ↦ typeACoveredCompactPlaneRotation_four_pi C hp (Ξ.e i))
    Ξ.hd (fun i ↦ hlevel₀.2 (Ξ.e i)) hA x₀ hx₀
    (fun i ↦ by simpa [typeAPetiteLastNegative, and_assoc] using hsign₀ i)
  have H₀W : HasPairedCompactHighestWeight Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d inferInstance μ₀ hs₀
      (weight 0) := ⟨x₀, hx₀, H₀.1, H₀.2⟩
  refine ⟨⟨hs₀, H₀W⟩, ?_⟩
  obtain ⟨a⟩ := a
  cases k with
  | zero =>
    let eN := (normalizerTensorTrivialEquiv D (μ₀.comp (N).subtype)).symm.trans a
    obtain ⟨ev⟩ := (typeBRightCompact_equiv_iff_normalizer C hp E hz hx μ₀ ρ hg₀ hρ.1
      (show HasTypeBRightCompactPlaneLevel C hp μ₀ 2 from ⟨hs₀, hlevel₀.mono (by norm_num)⟩)
      (show HasTypeBRightCompactPlaneLevel C hp ρ 2 from ⟨hsρ, hlevelρ₂⟩)).mpr ⟨eN⟩
    exact ⟨hsρ, HasPairedCompactHighestWeight.of_equiv Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d
      inferInstance μ₀ hs₀ inferInstance ρ hsρ (weight 0) ev H₀W⟩
  | succ l =>
    let T := (twoRowDeletionKernel (ι := J) l).toSubmodule ⊗[ℂ] F
    letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
    letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
    obtain ⟨ν, hsν, ev, hν⟩ := exists_smooth_compact_extension_of_normalizerEquiv
      (N).subtype inferInstance (inferInstance : Module.Finite ℂ T) ρ hsρ _ a
    let Z (u : U) := rootCompactGenerator (I := Iᵣ) (γ u)
      (typeACoveredCompactPlaneRotation_zero C hp u)
    have hlevelν : HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ν hsν Z 2 :=
      (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hsν hsρ ev Z 2).mpr hlevelρ₂
    have hνg (i : P) : ν (γ (Ξ.e i) (2 * Real.pi)) = -1 := by
      apply LinearMap.ext
      intro v
      rw [hfull]
      apply ev.injective
      have H := ev.toIntertwiningMap.isIntertwining ν ρ (γ (Ξ.e i) (2 * Real.pi)) v
      rw [hfull] at H
      exact (H.trans (hρ.1 (ev v))).trans (map_neg ev.toLinearEquiv v).symm
    choose q hq hw using fun i : P ↦ typeBRightCompactQuarter_rotation_data C hp (Ξ.e i)
    have hqw (i : P) : w (q i : N ⧸ D) = typeAPlaneSwap (typeAConsecutivePlaneEmbedding n) i := by
      rw [typeBRightCompactWeylEquiv_mk, hw i]
      exact congrArg₂ Equiv.swap (Ξ.he₀ i) (Ξ.he₁ i)
    obtain ⟨x, hxne, hsign⟩ := exists_typeA_spin_signs_on_covered_planes C hp Ξ.e Ξ.he₀ Ξ.he₁
      hfull hn μ₀ hg₀ b hc (l + 1) hk
    have HνW : HasPairedCompactHighestWeight Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d inferInstance ν hsν
        (weight (l + 1)) :=
      typeAGenuinePetite_highestWeight_of_normalizerTensor_extension hk
        (typeAConsecutivePlaneEmbedding n) Ξ.p Ξ.opp Ξ.ho Ξ.h
        Ξ.hneg Ξ.hinj Ξ.hpos Ξ.hsurj Ξ.hanti (typeAPetiteLastNegative b (l + 1)) (hlast (l + 1))
        Ξ.d D (N).subtype w inferInstance μ₀ hs₀ inferInstance ν hsν hν
        (fun i t ↦ γ (Ξ.e i) t)
        (fun i ↦ contMDiff_typeACoveredCompactPlaneRotation C hp (Ξ.e i))
        (fun i ↦ typeACoveredCompactPlaneRotation_zero C hp (Ξ.e i))
        (fun i ↦ typeACoveredCompactPlaneRotation_add C hp (Ξ.e i))
        (fun i ↦ typeACoveredCompactPlaneRotation_four_pi C hp (Ξ.e i))
        Ξ.hd (fun i ↦ hlevel₀.2 (Ξ.e i)) (fun i ↦ hlevelν.2 (Ξ.e i)) hνg hA q hq hqw x hxne hsign
    exact ⟨hsρ, HasPairedCompactHighestWeight.of_equiv Ξ.p Ξ.opp Ξ.ho Ξ.h Ξ.d
      inferInstance ν hsν inferInstance ρ hsρ (weight (l + 1)) ev HνW⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both actual quotient multiplicities of a right two-row restriction
are the same two-row representation, with the full actual quotient action. -/
theorem typeBRightCompactTwoRow_multiplicities
    (μ₀ : Representation ℂ R F) [IsIrreducible (μ₀.comp (Γ).subtype)]
    (k : ℕ) (ρ : Representation ℂ R V)
    (a : HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ) :
    Nonempty (Representation.Equiv
      (normalizerMultiplicityRepresentation D (μ₀.comp (N).subtype) (ρ.comp (N).subtype))
      ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom)) ∧
    Nonempty (Representation.Equiv
      (normalizerMultiplicityRepresentation D (ρ.comp (N).subtype) (μ₀.comp (N).subtype))
      ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom)) := by
  classical
  letI : Finite N := finite_typeBRightCompactNormalizer C
  letI : Finite D := inferInstance
  let c := typeBRightCompactNormalizerCartanEquiv C
  have hD : (μ₀.comp (N).subtype).comp (D).subtype =
      (μ₀.comp (Γ).subtype).comp c.toMonoidHom := rfl
  letI : IsIrreducible ((μ₀.comp (N).subtype).comp (D).subtype) := by
    rw [hD]
    exact (irreducible_comp_surjective_iff c.toMonoidHom c.surjective _).mpr inferInstance
  let σ := (typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom
  obtain ⟨a⟩ := a
  let cov := ((normalizerTensorUnitEquiv D (μ₀.comp (N).subtype) σ).trans
    (normalizerMultiplicityEquiv D (μ₀.comp (N).subtype) a)).symm
  obtain ⟨dualCov⟩ := nonempty_dual_representationEquiv cov.symm
  have self : Nonempty (Representation.Equiv (Representation.dual σ) σ) := by
    dsimp only [σ]
    rw [dual_comp_mulEquiv]
    exact (nonempty_representationEquiv_comp_mulEquiv_iff (w)
      (Representation.dual ((typeATwoRowFDRep n k).ρ)) (typeATwoRowFDRep n k).ρ).mpr
      ⟨(typeATwoRowFDRep_selfDual n k).symm⟩
  exact ⟨⟨cov⟩, ⟨(normalizerMultiplicityDualEquiv D (μ₀.comp (N).subtype)
    (ρ.comp (N).subtype)).trans (dualCov.trans self.some)⟩⟩

section ProductMultiplicity

variable {L : Type*} [Group L]
  (pL : L →* Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ)

local notation "Nₚ" => (orthogonalProductSplitNormalizer
  (Function.Embedding.inr : J ↪ Unit ⊕ J)).comap (pL.prodMap C.proj)
local notation "wₚ" => typeBRightCompactProductWeylAction C pL
local notation "Dₚ" => (wₚ).ker
local notation "qₚ" => (MonoidHom.snd L R).comp (Nₚ).subtype

set_option backward.isDefEq.respectTransparency false in
/-- The contravariant multiplicity for the full covered product normalizer
is inflated from the coordinate permutation factor of its full signed Weyl
quotient. This retains the entire original Weyl representation. -/
theorem typeBRightCompactTwoRow_fullProductMultiplicity
    (hL : Function.Surjective pL)
    (μ₀ : Representation ℂ R F) [IsIrreducible (μ₀.comp (Γ).subtype)]
    (k : ℕ) (ρ : Representation ℂ R V)
    (a : HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ) :
    Nonempty (Representation.Equiv
      (normalizerMultiplicityRepresentation Dₚ (ρ.comp qₚ) (μ₀.comp qₚ))
      ((typeATwoRowFDRep n k).ρ.comp
        (SemidirectProduct.rightHom.comp (QuotientGroup.kerLift wₚ)))) := by
  obtain ⟨e⟩ := (typeBRightCompactTwoRow_multiplicities C μ₀ k ρ a).2
  exact ⟨typeBRightCompactSingleFactorMultiplicityEquiv C pL hL ρ μ₀
    (typeATwoRowFDRep n k).ρ e⟩

end ProductMultiplicity

private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
private local instance {H : Type*} [Group H] (X : FDRep ℂ H) : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Every actual genuine inducing sign and every permitted degree occurs
with the stated highest weights and actual two-row multiplicities. The
preceding full-product theorem gives their full type B Weyl inflation. -/
theorem exists_typeBRightCompactSingleFactorRows (hn : 1 ≤ n) :
    ∃ (Ξ : TypeBRightCompactRowCoordinates C hp)
      (label : GenuineFiniteCartanClasses CΓ ≃ TypeASpinLabel n),
      ∀ (δ : FDRep ℂ Γ) (hi : IsIrreducible δ.ρ) (hg : (CΓ).IsGenuine δ.ρ),
        ∃ μ₀ : Representation ℂ R δ,
          μ₀.comp (Γ).subtype = δ.ρ ∧ C.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
          HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2) ∧
          HasTypeBRightCompactRowHighestWeight C hp Ξ (label (Quotient.mk _ ⟨δ, hi, hg⟩)) 0 μ₀ ∧
          ∀ k : ℕ, k ≤ r →
            let T := typeATwoRowFDRep n k ⊗[ℂ] δ
            letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
            letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
            ∃ ρ : Representation ℂ R T,
              IsTypeBRightCompactPetite C hp ρ ∧ HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ ∧
              HasTypeBRightCompactRowHighestWeight C hp Ξ (label (Quotient.mk _ ⟨δ, hi, hg⟩)) k ρ ∧
              Nonempty (Representation.Equiv
                (normalizerMultiplicityRepresentation D (μ₀.comp (N).subtype) (ρ.comp (N).subtype))
                ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom)) ∧
              Nonempty (Representation.Equiv
                (normalizerMultiplicityRepresentation D (ρ.comp (N).subtype) (μ₀.comp (N).subtype))
                ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom)) := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨Ξ⟩ := exists_typeBRightCompactRowCoordinates C hp
  obtain ⟨label, c, hcprod, hcχ⟩ := exists_typeBRightCompactCartanClassLabels C hp E hz hx Ξ
  refine ⟨Ξ, label, ?_⟩
  intro δ hi hg
  letI : IsIrreducible δ.ρ := hi
  letI : Nontrivial (Representation.asModule δ.ρ) :=
    IsSimpleModule.nontrivial ℂ[Γ] (Representation.asModule δ.ρ)
  letI : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  obtain ⟨μ₀, hres, hg₀, hi₀, hhalf, H⟩ :=
    exists_typeBRightCompactTwoRow_family C hp E hz hx hn δ.ρ hg
  letI : IsIrreducible (μ₀.comp (Γ).subtype) := hres.symm ▸ hi
  let b := label (Quotient.mk _ ⟨δ, hi, hg⟩)
  have hc (H : Even (n + 1)) (v : δ) :
      μ₀ ((Finset.univ : Finset P).toList.map (fun i ↦ γ (Ξ.e i) Real.pi)).prod v =
        ((-Complex.I) ^ r * (if b.val then -1 else 1)) • v := by
    rw [← hcprod H]
    exact (LinearMap.congr_fun (DFunLike.congr_fun hres (c H).val) v).trans (hcχ δ hi hg H v)
  let T₀ := typeATwoRowFDRep n 0 ⊗[ℂ] δ
  letI : Module ℝ T₀ := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ T₀ := IsScalarTower.restrictScalars ℝ ℂ _
  obtain ⟨ρ₀, hρ₀, a₀⟩ := H 0 (Nat.zero_le _)
  have hweight₀ := (typeBRightCompactTwoRow_highestWeights C hp E hz hx hn Ξ μ₀ hg₀ hhalf
    b hc 0 (Nat.zero_le _) ρ₀ hρ₀ a₀).1
  refine ⟨μ₀, hres, hg₀, hi₀, hhalf, hweight₀, ?_⟩
  intro k hk
  let T := typeATwoRowFDRep n k ⊗[ℂ] δ
  letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
  obtain ⟨ρ, hρ, a⟩ := H k hk
  have hweight := (typeBRightCompactTwoRow_highestWeights C hp E hz hx hn Ξ μ₀ hg₀ hhalf b hc
    k hk ρ hρ a).2
  obtain ⟨hcov, hcontra⟩ := typeBRightCompactTwoRow_multiplicities C μ₀ k ρ a
  exact ⟨ρ, hρ, a, hweight, hcov, hcontra⟩

end Langlands.RealCoveringGroups
