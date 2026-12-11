import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCoordinateRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCartanCliffordSpan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBSpinVolumeLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordHodge
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! # The spin volume element and consecutive half turns -/

noncomputable section

open Langlands.ClassicalAndExceptionalGroups CliffordAlgebra Matrix Module RealCoveringGroup

namespace Langlands.RealCoveringGroups

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => Fin (n + 1)
local notation "r" => ((n + 1) / 2)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "b" => Pi.basisFun ℝ J
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (s : ℝ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)
local notation "Cl" => CliffordAlgebra Q
local notation "u" => fun j : J ↦ CliffordAlgebra.ι Q (b j)

private theorem cliffordVolume_ofFn (h : Even (n + 1)) :
    (spinCliffordVolume («J» := J) s (by simpa using h)).val = (List.ofFn u).prod := by
  change cliffordOrderedBasis Q b Finset.univ = _
  rw [cliffordOrderedBasis_apply Q b (typeDCliffordCoordinate_ortho s)]
  change (List.ofFn (u ∘ (Finset.univ : Finset J).orderEmbOfFin rfl)).prod = _
  rw [List.ofFn_eq_map, ← List.map_map, Finset.listMap_orderEmbOfFin_finRange,
    Fin.sort_univ, ← List.ofFn_eq_map]

set_option backward.isDefEq.respectTransparency false in
/-- The product of the consecutive half turns has Clifford value
$s^r\Omega$, where $r$ is the number of planes. -/
theorem spinCliffordVolume_eq_consecutiveHalfRotations
    [TopologicalSpace Cl] [IsModuleTopology ℝ Cl] (hs : s = 1 ∨ s = -1)
    (C : AlgebraicDoubleCover SO L) (hp : IsCoveringMap (C.proj : L → SO))
    (E : L ≃ₜ* spinGroup Q)
    (hE : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (E g) : Module.End ℝ (J → ℝ)))
    (e : Fin r → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (h : Even (n + 1)) :
    (E (((Finset.univ : Finset (Fin r)).toList.map
      (fun i ↦ typeACoveredCompactPlaneRotation C hp (e i) Real.pi)).prod) : Cl) =
      (s ^ r) • (spinCliffordVolume («J» := J) s (by simpa using h)).val := by
  let B := cliffordOrderedBasis Q b
  letI : T2Space Cl := T2Space.of_injective_continuous B.equivFun.injective
    (IsModuleTopology.continuous_of_linearMap B.equivFun.toLinearMap)
  letI : T2Space L := E.symm.toHomeomorph.t2Space
  have hdim : 1 < Fintype.card J := by
    rw [Fintype.card_fin]
    obtain ⟨m, hm⟩ := h
    omega
  letI : PathConnectedSpace (spinGroup Q) := pathConnectedSpace_definite_spinGroup s hs hdim
  letI : ConnectedSpace L :=
    E.symm.surjective.connectedSpace E.symm.continuous
  let g (i : Fin r) := typeACoveredCompactPlaneRotation C hp (e i) Real.pi
  let L₀ := (Finset.univ : Finset (Fin r)).toList
  have hperm : L₀.Perm (List.finRange r) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange r)).mpr
    intro i
    simp [L₀]
  have hcomm : (L₀.map g).Pairwise Commute :=
    List.pairwise_map.mpr (List.pairwise_of_forall_mem_list
      (fun i _ j _ ↦ typeA_covered_consecutive_halfRotations_commute C hp e he₀ he₁ i j))
  have hp₀ := (hperm.map g).prod_eq' hcomm
  rw [show ((Finset.univ : Finset (Fin r)).toList.map
    (fun i ↦ typeACoveredCompactPlaneRotation C hp (e i) Real.pi)).prod =
      (List.ofFn g).prod by rw [List.ofFn_eq_map]; exact hp₀]
  let F : L →* Cl := (spinGroup Q).subtype.comp E.toMulEquiv.toMonoidHom
  change F (List.ofFn g).prod = _
  rw [map_list_prod, List.map_ofFn]
  have hg (i : Fin r) : F (g i) = s • (u (e i (.inl 0)) * u (e i (.inl 1))) := by
    change (E (typeACoveredCompactPlaneRotation C hp (e i) Real.pi) : Cl) = _
    simpa only [Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_smul, one_smul, zero_add] using
      typeACoveredCompact_rotation_clifford s hs C hp E hE (e i) Real.pi
  let a (i : Fin r) := u (e i (.inl 0)) * u (e i (.inl 1))
  change (List.ofFn (fun i : Fin r ↦ F (g i))).prod = _
  rw [show (fun i : Fin r ↦ F (g i)) = (fun i : Fin r ↦ s • a i) from funext hg]
  rw [show (List.ofFn (fun i : Fin r ↦ s • a i)).prod =
      s ^ r • (List.ofFn a).prod by
    simpa only [List.map_ofFn, Function.comp_def, List.length_ofFn] using
      (List.smul_prod (List.ofFn a) s).symm, cliffordVolume_ofFn s h]
  congr 1
  have h₂ : 2 * r = n+1 := by obtain ⟨m, hm⟩ := h; omega
  rw [List.ofFn_congr h₂.symm u, List.ofFn_mul', List.prod_flatten, List.map_ofFn]
  apply congrArg (fun f : Fin r → Cl ↦ (List.ofFn f).prod)
  funext i
  simp [a, List.ofFn_succ, he₀, he₁, typeAConsecutivePlaneEmbedding, typeAConsecutivePairIndex]

/-- A scalar on the consecutive half turns gives the corresponding
scalar on the even volume element. -/
theorem spinCliffordVolume_character_of_halfRotations
    [TopologicalSpace Cl] [IsModuleTopology ℝ Cl] (hs : s = 1 ∨ s = -1)
    (C : AlgebraicDoubleCover SO L) (hp : IsCoveringMap (C.proj : L → SO))
    (E : L ≃ₜ* spinGroup Q)
    (hE : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Q (E g) : Module.End ℝ (J → ℝ)))
    (e : Fin r → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (h : Even (n + 1))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (ρ : CliffordAlgebra.even Q →ₐ[ℝ] Module.End ℂ V) (η : ℂ)
    (hχ : ρ (evenCliffordSpinInclusion (E (((Finset.univ : Finset (Fin r)).toList.map
      (fun i ↦ typeACoveredCompactPlaneRotation C hp (e i) Real.pi)).prod))) =
      ((-Complex.I) ^ r * η) • (1 : Module.End ℂ V)) :
    ρ (spinCliffordVolume («J» := J) s (by simpa using h)) =
      ((s : ℂ) ^ r * (-Complex.I) ^ r * η) • (1 : Module.End ℂ V) := by
  let Ω := spinCliffordVolume («J» := J) s (by simpa using h)
  have hvol : evenCliffordSpinInclusion (E (((Finset.univ : Finset (Fin r)).toList.map
      (fun i ↦ typeACoveredCompactPlaneRotation C hp (e i) Real.pi)).prod)) = (s ^ r) • Ω :=
    Subtype.ext (spinCliffordVolume_eq_consecutiveHalfRotations s hs C hp E hE e he₀ he₁ h)
  rw [hvol, map_smul] at hχ
  have hss : (s ^ r) * (s ^ r) = 1 := by rw [← mul_pow]; rcases hs with h | h <;> norm_num [h]
  have he := congrArg (fun x : Module.End ℂ V ↦ (s ^ r) • x) hχ
  rw [smul_smul, hss, one_smul, ← algebraMap_smul ℂ (s ^ r), map_pow, smul_smul] at he
  simpa [Ω, mul_assoc] using he

section ComplexVolume

open scoped BigOperators

local notation "Qr" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "w" => (fun _ : J ↦ (-1 : ℝ))
local notation "Qc" => QuadraticMap.weightedSumSquares ℂ (fun j : J ↦ (w j : ℂ))
local notation "b" => Pi.basisFun ℂ J

set_option quotPrecheck false in
local notation "halfTurns[" cover "," covering "," planes "]" =>
  ((Finset.univ : Finset (Fin r)).toList.map
    (fun i ↦ typeACoveredCompactPlaneRotation cover covering (planes i) Real.pi)).prod

set_option maxHeartbeats 1600000 in
/-- The normalized volume is the precise complex scalar multiple of the
actual product of the consecutive half rotations. -/
theorem orthogonal_normalizedVolume_eq_halfTurns
    [TopologicalSpace (CliffordAlgebra Qr)] [IsModuleTopology ℝ (CliffordAlgebra Qr)]
    (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
    (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup J ℝ))
    (E : L ≃ₜ* spinGroup Qr)
    (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qr (E g) : Module.End ℝ (J → ℝ)))
    (e : Fin r → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (hComplex : ∀ i j, i ≠ j → (Qc).IsOrtho (b i) (b j))
    (he : Even (n + 1)) :
    typeBEvenNormalizedVolume hComplex (by simpa only [Fintype.card_fin] using he) =
      (Complex.I ^ cliffordMonomialSquareExponent (n + 1) * (-1 : ℂ)^r) •
        typeBRightComplexCliffordHom E.toMulEquiv halfTurns[C,hp,e] := by
  let Ω := spinCliffordVolume («J» := J) (-1) (by simpa only [Fintype.card_fin] using he)
  have hreal : evenCliffordSpinInclusion (E halfTurns[C,hp,e]) = (-1 : ℝ)^r • Ω := by
    apply Subtype.ext
    exact spinCliffordVolume_eq_consecutiveHalfRotations (-1) (Or.inr rfl)
      C hp E hx e he₀ he₁ he
  have hc : typeBRightComplexCliffordHom E.toMulEquiv halfTurns[C,hp,e] =
      (-1 : ℂ)^r • complexifyCoordinateEvenClifford w Ω := by
    change complexifyCoordinateEvenClifford w (evenCliffordSpinInclusion (E halfTurns[C,hp,e])) = _
    rw [hreal, map_smul, ← algebraMap_smul ℂ ((-1 : ℝ)^r), map_pow]
    simp only [map_neg, map_one]
  let a : {a : Finset J // Even a.card} := ⟨Finset.univ, by simpa using he⟩
  have hΩ : Ω = cliffordOrderedEvenBasis Qr (Pi.basisFun ℝ J)
      (typeDCliffordCoordinate_ortho (-1)) a := by
    apply Subtype.ext
    rw [cliffordOrderedEvenBasis_val]
    rfl
  have hcomplex := complexifyCoordinateEvenClifford_basis w
    (typeDCliffordCoordinate_ortho (-1)) hComplex a
  rw [← hΩ] at hcomplex
  change _ = _ • typeBRightComplexCliffordHom E.toMulEquiv halfTurns[C,hp,e]
  rw [hc, smul_smul, hcomplex]
  unfold typeBEvenNormalizedVolume
  congr 1
  rw [mul_assoc, ← mul_pow]
  norm_num

set_option maxHeartbeats 1600000 in
/-- A normalized-volume scalar gives the actual half-turn character
with the phase used in the original spin labels. -/
theorem orthogonal_halfTurns_character_of_normalizedVolume
    [TopologicalSpace (CliffordAlgebra Qr)] [IsModuleTopology ℝ (CliffordAlgebra Qr)]
    (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
    (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup J ℝ))
    (E : L ≃ₜ* spinGroup Qr)
    (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
      (spinVectorAction Qr (E g) : Module.End ℝ (J → ℝ)))
    (e : Fin r → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (hComplex : ∀ i j, i ≠ j → (Qc).IsOrtho (b i) (b j))
    (he : Even (n + 1))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : CliffordAlgebra.even Qc →ₐ[ℂ] Module.End ℂ V) (η : ℂ)
    (hη : T (typeBEvenNormalizedVolume hComplex (by simpa only [Fintype.card_fin] using he)) =
      η • (1 : Module.End ℂ V)) :
    (T.toMonoidHom.comp (typeBRightComplexCliffordHom E.toMulEquiv)) halfTurns[C,hp,e] =
      ((-Complex.I)^r * η) • (1 : Module.End ℂ V) := by
  have hr : n + 1 = 2 * r := by obtain ⟨m, hm⟩ := he; omega
  have hphase : (-Complex.I)^r *
      (Complex.I ^ cliffordMonomialSquareExponent (n + 1) * (-1 : ℂ)^r) = 1 := by
    rw [show cliffordMonomialSquareExponent (n + 1) =
      cliffordMonomialSquareExponent (2 * r) from congrArg cliffordMonomialSquareExponent hr]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using typeB_evenSpinVolume_phase r
  have h := congrArg T
    (orthogonal_normalizedVolume_eq_halfTurns C hp E hx e he₀ he₁ hComplex he)
  rw [hη, map_smul] at h
  have h' := congrArg (fun x : Module.End ℂ V ↦ (-Complex.I)^r • x) h
  rw [smul_smul, smul_smul, hphase, one_smul] at h'
  exact h'.symm

end ComplexVolume

end Langlands.RealCoveringGroups
