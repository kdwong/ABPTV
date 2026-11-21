import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCoordinateRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordHodge
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteSpinSigns
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPathConnected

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
  have hm : (Finset.univ : Finset J).card = n + 1 := by simp
  have he : (fun i : Fin (Finset.univ : Finset J).card ↦ (Fin.cast hm i : J)) =
      (fun i ↦ (Set.powersetCard.orderIsoOfFin
        (Set.powersetCard.ofCard (s := (Finset.univ : Finset J)) rfl) i : J)) :=
    Finset.orderEmbOfFin_unique rfl (fun _ ↦ Finset.mem_univ _) (Fin.cast_strictMono _)
  rw [List.ofFn_congr hm]
  apply congrArg List.prod
  apply congrArg (fun f : J → Cl ↦ List.ofFn f)
  funext i
  have hi := congrFun he (Fin.cast hm.symm i)
  have hc : Fin.cast hm (Fin.cast hm.symm i) = i := Fin.ext rfl
  exact congrArg u (hi.symm.trans hc)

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
  have hcomm : (L₀.map g).Pairwise Commute := by
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact typeA_covered_consecutive_halfRotations_commute C hp e he₀ he₁ i j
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
  have hprod (l : List (Fin r)) : (l.map (fun i ↦ s • a i)).prod = s ^ l.length • (l.map a).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih, smul_mul_smul_comm, pow_succ,
        mul_comm s]
  change (List.ofFn (fun i : Fin r ↦ F (g i))).prod = _
  rw [show (fun i : Fin r ↦ F (g i)) = (fun i : Fin r ↦ s • a i) from funext hg]
  rw [List.ofFn_eq_map, hprod, List.length_finRange, cliffordVolume_ofFn s h]
  congr 1
  have h₂ : 2 * r = n+1 := by obtain ⟨m, hm⟩ := h; omega
  let v (j : ℕ) : Cl := if hj : j < n+1 then u ⟨j,hj⟩ else 1
  have he (i : Fin r) : a i = v (2 * i.val) * v (2 * i.val + 1) := by
    have hi := i.isLt
    have hi₀ : 2 * i.val < n + 1 := by omega
    have hi₁ : 2 * i.val + 1 < n + 1 := by omega
    dsimp only [a]
    rw [he₀, he₁]
    simp only [v, dif_pos hi₀, dif_pos hi₁]
    rfl
  have hu (i : Fin (n+1)) : u i = v i.val := by
    simp only [v, dif_pos i.isLt]
  rw [← List.ofFn_eq_map, show a = _ from funext he, show u = _ from funext hu,
    list_ofFn_val_eq_range_map (fun j ↦ v (2 * j) * v (2 * j + 1)) r,
    list_ofFn_val_eq_range_map v (n + 1)]
  rw [show List.range (n + 1) = List.range (2 * r) from congrArg List.range h₂.symm]
  exact (orderedPairProduct v r).symm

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

end Langlands.RealCoveringGroups
