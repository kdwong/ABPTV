import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticLiftedSignLattice
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DefiniteSpinActualCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedPermutationGenerators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCoverRotationKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalCartanCurves
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCentralRadical
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASpinLabels
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorPrescribedWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorRotations

/-! # Based lifts of the compact coordinate-plane rotations -/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open scoped SpecialOrthogonalCayley

theorem representation_listProduct_apply_of_eigenvector
    {K F T : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    (μ : Representation ℂ K F) (a : T → K) (z : T → ℂ) (v : F)
    (hv : ∀ i, μ (a i) v = z i • v) (l : List T) :
    μ (l.map a).prod v = (l.map z).prod • v := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
    rw [ih, map_smul, hv, smul_smul, mul_comm]

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "Mat" => Matrix J J ℝ
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "PlaneEquiv" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ)))

/-- The charted space on the compact covering group is pulled back
from the Cayley atlas of its special orthogonal quotient. -/
@[instance_reducible]
def typeACoveredCompactChartedSpace : ChartedSpace ↥S L :=
  localHomeomorphPullbackChartedSpace (f := (C.proj : L → SO)) hp.isLocalHomeomorph

/-- The continuous rotation lift based at the identity, for each
oriented coordinate plane in the special orthogonal quotient. -/
theorem exists_typeA_compact_plane_rotation_lift (q : L →* SO)
    (hq : IsCoveringMap (q : L → SO)) (e : PlaneEquiv) :
    ∃! γ : ContinuousMap ℝ L, γ 0 = 1 ∧
      (fun t : ℝ ↦ q (γ t)) = (fun t : ℝ ↦ typeACompactPlaneRotation e t) ∧
      ∀ s t, γ (s + t) = γ s * γ t := by
  let F : Multiplicative ℝ →* SO :=
    { toFun := fun t ↦ typeACompactPlaneRotation e t.toAdd
      map_one' := typeACompactPlaneRotation_zero e
      map_mul' := fun s t ↦ typeACompactPlaneRotation_add e s.toAdd t.toAdd }
  exact existsUnique_covering_additiveMap_lift q hq F
    (contMDiff_typeACompactPlaneRotation_cayley e).continuous

/-- The unique rotation in the compact cover with given projected
oriented plane rotation and identity initial point. -/
def typeACoveredCompactPlaneRotation (e : PlaneEquiv) : ContinuousMap ℝ L :=
  (exists_typeA_compact_plane_rotation_lift C.proj hp e).choose

@[simp] theorem typeACoveredCompactPlaneRotation_zero
    (e : PlaneEquiv) :
    typeACoveredCompactPlaneRotation C hp e 0 = 1 :=
  (exists_typeA_compact_plane_rotation_lift C.proj hp e).choose_spec.1.1

@[simp] theorem typeACoveredCompactPlaneRotation_proj
    (e : PlaneEquiv) (t : ℝ) :
    C.proj (typeACoveredCompactPlaneRotation C hp e t) = typeACompactPlaneRotation e t :=
  congrFun (exists_typeA_compact_plane_rotation_lift C.proj hp e).choose_spec.1.2.1 t

/-- The identity-based lift of the rotation is a one-parameter subgroup. -/
theorem typeACoveredCompactPlaneRotation_add (e : PlaneEquiv) (s t : ℝ) :
    typeACoveredCompactPlaneRotation C hp e (s + t) =
      typeACoveredCompactPlaneRotation C hp e s * typeACoveredCompactPlaneRotation C hp e t :=
  (exists_typeA_compact_plane_rotation_lift C.proj hp e).choose_spec.1.2.2 s t

/-- Every lifted plane rotation has period four pi. -/
theorem typeACoveredCompactPlaneRotation_four_pi (e : PlaneEquiv) :
    typeACoveredCompactPlaneRotation C hp e (4 * Real.pi) = 1 := by
  have hz : C.proj (typeACoveredCompactPlaneRotation C hp e (2 * Real.pi)) = 1 := by
    rw [typeACoveredCompactPlaneRotation_proj, typeACompactPlaneRotation_two_pi]
  rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring,
    typeACoveredCompactPlaneRotation_add]
  rcases (C.kernel_iff _).mp hz with h | h
  · rw [h, one_mul]
  · rw [h, C.z_mul_z]

/-- The two ordered entries of each consecutive coordinate plane. -/
def typeAConsecutivePlaneEmbedding (n : ℕ) : Fin ((n + 1) / 2) × Bool ↪ Fin (n + 1) where
  toFun z := if z.2 then (typeAConsecutivePairIndex z.1).succ
    else (typeAConsecutivePairIndex z.1).castSucc
  inj' x y h := by
    rcases x with ⟨i, b⟩
    rcases y with ⟨j, c⟩
    have hval := congrArg Fin.val h
    cases b <;> cases c <;>
      simp_all [typeAConsecutivePairIndex, Fin.ext_iff] <;> omega

/-- The pulled-back atlas makes the covered compact group a Lie group. -/
theorem typeACoveredCompactLieGroup :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    LieGroup Iₒ ∞ L :=
  localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph

/-- The lifted rotation is smooth for the pulled-back atlas. -/
theorem contMDiff_typeACoveredCompactPlaneRotation (e : PlaneEquiv) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    ContMDiff 𝓘(ℝ, ℝ) Iₒ ∞ (typeACoveredCompactPlaneRotation C hp e) := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
  apply (contMDiff_into_pullback (V := ↥S) hp.isLocalHomeomorph).mpr
  refine ⟨(typeACoveredCompactPlaneRotation C hp e).continuous, ?_⟩
  change ContMDiff 𝓘(ℝ, ℝ) Iₒ ∞ (fun t ↦ C.proj (typeACoveredCompactPlaneRotation C hp e t))
  have he := funext (typeACoveredCompactPlaneRotation_proj C hp e)
  rw [he]; exact contMDiff_typeACompactPlaneRotation_cayley e

section ConsecutiveMatrices

local notation "a" => fun i : P ↦ typeAConsecutivePlaneEmbedding n (i, false)
local notation "b" => fun i : P ↦ typeAConsecutivePlaneEmbedding n (i, true)

/-- The skew matrix of the positive infinitesimal rotation on the
prescribed consecutive plane. -/
def typeAConsecutivePlaneGenerator (i : P) : Mat :=
  Matrix.single (a i) (b i) 1 - Matrix.single (b i) (a i) 1

private theorem endpoints_distinct (i : P) : a i ≠ b i :=
  (typeAConsecutivePlaneEmbedding n).injective.ne (by simp)

private theorem endpoints_disjoint {i j : P} (hij : i ≠ j) (u v : Bool) :
    typeAConsecutivePlaneEmbedding n (i, u) ≠ typeAConsecutivePlaneEmbedding n (j, v) :=
  fun h ↦ hij (congrArg Prod.fst ((typeAConsecutivePlaneEmbedding n).injective h))

private theorem exists_consecutivePlaneEndpoint (j : J) (hj : j.val < 2 * ((n + 1) / 2)) :
    ∃ i : P, j = a i ∨ j = b i := by
  let i : P := ⟨j.val / 2, by omega⟩
  refine ⟨i, ?_⟩
  by_cases h : j.val % 2 = 0
  · left
    apply Fin.ext; change j.val = 2 * (j.val / 2); omega
  · right
    apply Fin.ext; change j.val = 2 * (j.val / 2) + 1; omega

private theorem commute_skewPlane_entries (X : Mat) (i : P)
    (h : Commute X (typeAConsecutivePlaneGenerator i)) :
    ∀ j, j ≠ a i → j ≠ b i → X j (a i) = 0 ∧ X j (b i) = 0 := by
  intro j hj₀ hj₁
  have entry (v : J) := congrArg (fun M : Mat ↦ M j v) h.eq
  have hab := endpoints_distinct i
  have h₀ := entry (b i)
  have h₁ := entry (a i)
  simp [typeAConsecutivePlaneGenerator, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, hj₀, hj₁, hab, hab.symm] at h₀ h₁
  exact ⟨h₀, h₁⟩

/-- The common centralizer of the consecutive plane generators in the
skew matrices is their real linear span. -/
theorem typeAConsecutivePlaneGenerator_selfCentralizing (X : Mat) (hX : Xᵀ = -X) :
    (∀ i : P, Commute X (typeAConsecutivePlaneGenerator i)) ↔
      X ∈ Submodule.span ℝ (Set.range (typeAConsecutivePlaneGenerator (n := n))) := by
  classical
  have hskew (u v : J) : X u v = -X v u := congrArg (fun M : Mat ↦ M v u) hX
  have hdiag (u : J) : X u u = 0 := by linarith [hskew u u]
  have hzeros (i j : P) (hij : i ≠ j) :
      typeAConsecutivePlaneGenerator i * typeAConsecutivePlaneGenerator j = 0 := by
    simp [typeAConsecutivePlaneGenerator, Matrix.mul_sub, Matrix.sub_mul, endpoints_disjoint hij]
  constructor
  · intro h
    rw [skewMatrix_eq_sum_single_sub_single X hX]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ ↦
      Submodule.sum_mem _ fun v _ ↦ ?_)
    by_cases hz : X u v = 0
    · rw [hz, zero_smul]; exact Submodule.zero_mem _
    by_cases hv : v.val < 2 * ((n + 1) / 2)
    · obtain ⟨i, rfl | rfl⟩ := exists_consecutivePlaneEndpoint v hv
      all_goals
        have hab := endpoints_distinct i
        have hmem : typeAConsecutivePlaneGenerator i ∈
            Submodule.span ℝ (Set.range (typeAConsecutivePlaneGenerator (n := n))) :=
          Submodule.subset_span ⟨i, rfl⟩
        by_cases ha : u = a i <;> by_cases hb : u = b i
        all_goals
          subst_vars
          first
          | contradiction
          | exact (hz (hdiag _)).elim
          | simpa only [typeAConsecutivePlaneGenerator, neg_sub] using
              Submodule.smul_mem _ (X (b i) (a i)) (Submodule.neg_mem _ hmem)
          | exact Submodule.smul_mem _ _ hmem
          | exact (hz ((commute_skewPlane_entries X i (h i) u ha hb).1)).elim
          | exact (hz ((commute_skewPlane_entries X i (h i) u ha hb).2)).elim
    · have hno (i : P) : v ≠ a i ∧ v ≠ b i := by
        have hi := i.isLt
        constructor <;> intro h
        · have he := congrArg Fin.val h; change v.val = 2 * i.val at he; omega
        · have he := congrArg Fin.val h; change v.val = 2 * i.val + 1 at he; omega
      apply (hz ?_).elim
      by_cases hu : u.val < 2 * ((n + 1) / 2)
      · obtain ⟨i, rfl | rfl⟩ := exists_consecutivePlaneEndpoint u hu
        · rw [hskew, (commute_skewPlane_entries X i (h i) v (hno i).1 (hno i).2).1, neg_zero]
        · rw [hskew, (commute_skewPlane_entries X i (h i) v (hno i).1 (hno i).2).2, neg_zero]
      · have he : u = v := Fin.ext (by have hu' := u.isLt; have hv' := v.isLt; omega)
        rw [he, hdiag]
  · intro h i
    refine Commute.span_left (R := ℝ)
      (s := Set.range (typeAConsecutivePlaneGenerator (n := n)))
      (x := typeAConsecutivePlaneGenerator i) ?_ X h
    rintro Y ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j; exact Commute.refl _
    · exact (hzeros j i hj).trans (hzeros i j (Ne.symm hj)).symm


variable {U : Type*} [Fintype U] [DecidableEq U] (e : Fin ((n + 1) / 2) → (Fin 2 ⊕ U) ≃ Fin (n + 1))
  (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
  (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))

include he₀ he₁ in
/-- The consecutive rotations commute. An identity product has integral
angles in units of two pi; in even dimension the half-turn product is minus the identity. -/
theorem typeA_consecutivePlaneRotations_properties :
    (∀ (i j : P) (s t : ℝ),
      Commute (typeACompactPlaneRotation (e i) s) (typeACompactPlaneRotation (e j) t)) ∧
    (∀ t : P → ℝ, ((Finset.univ : Finset P).toList.map
        (fun i ↦ typeACompactPlaneRotation (e i) (t i))).prod = (1 : SO) →
      ∀ i, ∃ m : ℤ, (m : ℝ) * (2 * Real.pi) = t i) ∧
    ∀ hn : 2 * ((n + 1) / 2) = n + 1,
      (((Finset.univ : Finset P).toList.map
        (fun i ↦ typeACompactPlaneRotation (e i) Real.pi)).prod : SO).val = (-1 : Mat) := by
  classical
  obtain ⟨opp, ho, p, h, F, basis, hpair, hfix, hh, hinj, hpos, hsurj, _, hF, _, hb⟩ :=
    exists_typeA_consecutivePairing_height_comparison (n := n)
  obtain ⟨_, _, _, hrot₀⟩ := exists_specialOrthogonalCayleyPairedRotations_with_matrix
    opp ho p e (fun i ↦ (he₀ i).trans (hpair i).1.symm)
    (fun i ↦ (he₁ i).trans (hpair i).2.symm) F hF basis hb
  let σ : Representation ℂ SO (J → ℂ) := (Matrix.toLinAlgEquiv').toMonoidHom.comp
    ((Algebra.ofId ℝ ℂ).mapMatrix.toMonoidHom.comp (Matrix.specialOrthogonalGroup J ℝ).subtype)
  have hσ : Function.Injective σ :=
    (Matrix.toLinAlgEquiv' : (Matrix J J ℂ) ≃ₐ[ℂ] Module.End ℂ (J → ℂ)).injective.comp
      ((Matrix.map_injective Complex.ofReal_injective).comp Subtype.val_injective)
  let weight (i : P) (t : ℝ) (x : J) : ℂ := Complex.exp
    ((((if x = opp (p i) then (1 : ℤ) else 0) -
      (if x = p i then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ))
  have hrot (i : P) (t : ℝ) (x : J) :
      σ (typeACompactPlaneRotation (e i) t) (basis x) = weight i t x • basis x := hrot₀ i t x
  let R (t : P → ℝ) : SO := ((Finset.univ : Finset P).toList.map
    (fun i ↦ typeACompactPlaneRotation (e i) (t i))).prod
  have hprod (t : P → ℝ) (x : J) :
      σ (R t) (basis x) = (∏ i, weight i (t i) x) • basis x := by
    simpa only [Finset.prod_map_toList] using
      representation_listProduct_apply_of_eigenvector σ
        (fun i ↦ typeACompactPlaneRotation (e i) (t i))
        (fun i ↦ weight i (t i) x) (basis x) (fun i ↦ hrot i (t i) x) Finset.univ.toList
  have hpq (i j : P) : p i ≠ opp (p j) := by
    intro he
    have he' := congrArg h he
    rw [hh] at he'; linarith [hpos i, hpos j]
  have hqp (i j : P) : opp (p i) ≠ p j := (hpq j i).symm
  have hwPos (i j : P) (t : ℝ) : weight j t (p i) =
      if j = i then Complex.exp (-Complex.I * (t : ℂ)) else 1 := by
    by_cases hji : j = i
    · subst j; simp [weight, hpq i i]
    · have hne : p i ≠ p j := p.injective.ne (Ne.symm hji)
      simp [weight, hpq i j, hne, hji]
  have hwNeg (i j : P) (t : ℝ) : weight j t (opp (p i)) =
      if j = i then Complex.exp (Complex.I * (t : ℂ)) else 1 := by
    by_cases hji : j = i
    · subst j; simp [weight, hqp i i]
    · have hne : opp (p i) ≠ opp (p j) := ho.injective.ne (p.injective.ne (Ne.symm hji))
      simp [weight, hqp i j, hne, hji]
  have hphase (i : P) (t : P → ℝ) (ε : Bool) :
      σ (R t) (basis (if ε then p i else opp (p i))) =
        Complex.exp ((if ε then (-1 : ℂ) else 1) * Complex.I * (t i : ℂ)) •
          basis (if ε then p i else opp (p i)) := by
    rw [hprod]; congr 1
    cases ε <;> simp [hwPos, hwNeg]
  refine ⟨?_, ?_, ?_⟩
  · intro i j s t
    apply hσ; rw [map_mul, map_mul]; apply basis.ext; intro x
    simp only [Module.End.mul_apply, hrot, map_smul, smul_smul]
    rw [mul_comm]
  · intro t ht i
    have he := hphase i t false
    rw [show R t = 1 from ht, map_one, Module.End.one_apply] at he
    have heq : Complex.exp (Complex.I * (t i : ℂ)) = 1 := by
      apply smul_left_injective ℂ (basis.ne_zero (opp (p i)))
      simpa using he.symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp heq
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simpa [Complex.mul_im, Complex.mul_re] using him.symm
  · intro hn
    have hpaired (x : J) : ∃ i : P, x = p i ∨ x = opp (p i) := by
      obtain ⟨i, hi | hi⟩ := exists_consecutivePlaneEndpoint x (by omega)
      · exact ⟨i, Or.inr (hi.trans (hpair i).1.symm)⟩
      · exact ⟨i, Or.inl (hi.trans (hpair i).2.symm)⟩
    have hplus : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      simpa [mul_comm] using Complex.exp_pi_mul_I
    have hminus : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
      simpa [mul_comm, neg_mul] using Complex.exp_neg_pi_mul_I
    have ha : σ (R (fun _ ↦ Real.pi)) = -(1 : Module.End ℂ (J → ℂ)) := by
      apply basis.ext; intro x
      obtain ⟨i, rfl | rfl⟩ := hpaired x
      · simpa [hminus] using hphase i (fun _ ↦ Real.pi) true
      · simpa [hplus] using hphase i (fun _ ↦ Real.pi) false
    have hM : (R (fun _ ↦ Real.pi)).val.map (algebraMap ℝ ℂ) = (-1 : (Matrix J J ℂ)) := by
      apply (Matrix.toLinAlgEquiv' : (Matrix J J ℂ) ≃ₐ[ℂ] Module.End ℂ (J → ℂ)).injective
      change σ (R (fun _ ↦ Real.pi)) = _
      simpa only [map_neg, map_one] using ha
    change (R (fun _ ↦ Real.pi)).val = (-1 : Mat)
    apply Matrix.map_injective Complex.ofReal_injective
    have hneg : (-1 : Mat).map (algebraMap ℝ ℂ) = (-1 : (Matrix J J ℂ)) := by
      ext i j
      change (algebraMap ℝ ℂ) (-(if i = j then (1 : ℝ) else 0)) =
        -(if i = j then (1 : ℂ) else 0)
      split_ifs <;> norm_num
    exact hM.trans hneg.symm

end ConsecutiveMatrices

section Reversals

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Diagonal signs preserve or reverse an oriented coordinate rotation
according as the two signs on its plane agree or differ. -/
theorem typeA_planeRotation_mul_signs {U : Type*} [Fintype U] [DecidableEq U] (e : Fin 2 ⊕ U ≃ κ)
    (d : determinantOneDiagonalSigns κ) (t : ℝ) :
    let a := d.val (e (.inl 0))
    let b := d.val (e (.inl 1))
    let g := diagonalSignsToSpecialOrthogonal d
    g * typeACompactPlaneRotation e t =
      typeACompactPlaneRotation e (if a = b then t else -t) * g := by
  intro a b g
  have hs : ((d.val (e (.inl 0)) : ℤ) : ℝ) * ((d.val (e (.inl 1)) : ℤ) : ℝ) * t =
      (if a = b then t else -t) := by
    rcases Int.units_eq_one_or a with ha | ha <;>
      rcases Int.units_eq_one_or b with hb | hb <;> simp_all [a, b]
  apply Subtype.ext
  change Matrix.diagonal (fun i ↦ ((d.val i : ℤ) : ℝ)) * (typeACompactPlaneRotation e t).val =
    (typeACompactPlaneRotation e (if a = b then t else -t)).val *
      Matrix.diagonal (fun i ↦ ((d.val i : ℤ) : ℝ))
  simpa only [hs] using typeACompactPlaneRotation_mul_signDiagonal e d.val t

variable {G K : Type*} [Group G] [TopologicalSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- A projected commutation relation lifts along a continuous curve through the identity. -/
theorem commute_lifted_curve_of_covering (p : K →* G) (hp : IsCoveringMap (p : K → G))
    (γ : ℝ → K) (hγ : Continuous γ) (h0 : γ 0 = 1) (g : K)
    (hcomm : ∀ s, Commute (p g) (p (γ s))) (t : ℝ) : Commute g (γ t) := by
  exact congrFun (hp.eq_of_comp_eq (continuous_const.mul hγ) (hγ.mul continuous_const)
    (a := (0 : ℝ)) (funext fun s ↦ by
      simpa only [Function.comp_apply, Pi.mul_apply, map_mul] using (hcomm s).eq) (by simp [h0])) t

/-- Conjugation between two projected rotations lifts uniquely through the identity,
with either orientation of the target parameter. -/
theorem conjugate_lifted_plane_rotations_of_covering
    (p : K →* G) (hp : IsCoveringMap (p : K → G)) (γ η : ℝ → K)
    (hγ : Continuous γ) (hη : Continuous η) (h0 : γ 0 = 1) (hη0 : η 0 = 1)
    (g : K) (ε : Bool)
    (hproj : ∀ t, p g * p (γ t) * (p g)⁻¹ = p (η (if ε then t else -t))) :
    ∀ t, g * γ t * g⁻¹ = η (if ε then t else -t) := by
  intro t
  have hcg : Continuous (fun s : ℝ ↦ g * γ s * g⁻¹) :=
    (continuous_const.mul hγ).mul continuous_const
  have hηc : Continuous (fun s : ℝ ↦ η (if ε then s else -s)) := by
    cases ε <;> first | exact hη.comp continuous_neg | exact hη
  refine congrFun (hp.eq_of_comp_eq hcg hηc (a := (0 : ℝ)) ?_
    (by simp [h0, hη0])) t
  funext s
  simpa only [Function.comp_apply, map_mul, map_inv] using hproj s

end Reversals

/-- The half rotations of the disjoint ordered planes commute in the
cover. This follows by lifting conjugation through the identity. -/
theorem typeA_covered_consecutive_halfRotations_commute (e : P → PlaneEquiv)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true)) (i j : P) :
    Commute (typeACoveredCompactPlaneRotation C hp (e i) Real.pi)
      (typeACoveredCompactPlaneRotation C hp (e j) Real.pi) := by
  let γ := typeACoveredCompactPlaneRotation C hp
  exact commute_lifted_curve_of_covering C.proj hp (γ (e j)) (γ (e j)).continuous
    (typeACoveredCompactPlaneRotation_zero C hp (e j)) (γ (e i) Real.pi)
    (fun t ↦ by simpa only [γ, typeACoveredCompactPlaneRotation_proj C hp] using
      (typeA_consecutivePlaneRotations_properties e he₀ he₁).1 i j Real.pi t) Real.pi

section Endpoints

set_option quotPrecheck false

local notation "DiagonalSignGroup" => determinantOneDiagonalSigns J
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

private def pairDiagonalSigns (i j : J) : DiagonalSignGroup :=
  ⟨Pi.mulSingle i (-1 : ℤˣ) * Pi.mulSingle j (-1 : ℤˣ), by
    change (∏ k, Pi.mulSingle (M := fun _ : J ↦ ℤˣ) i (-1) k *
      Pi.mulSingle (M := fun _ : J ↦ ℤˣ) j (-1) k) = 1
    rw [Finset.prod_mul_distrib]; simp⟩

private theorem pairDiagonalSigns_same (i : J) : pairDiagonalSigns i i = 1 := by
  apply Subtype.ext; funext k
  by_cases h : i = k <;> simp [pairDiagonalSigns, Pi.mulSingle_apply, h]

/-- The determinant-one diagonal signs are generated by changing two
signs at a time. -/
theorem typeA_pairDiagonalSigns_generate
    (H : Subgroup DiagonalSignGroup) (h : ∀ i j : J, i ≠ j → pairDiagonalSigns i j ∈ H) : H = ⊤ := by
  apply top_unique; intro d _
  have hf (i j : J) :
      Pi.mulSingle i (-1 : ℤˣ) * Pi.mulSingle j (-1 : ℤˣ) ∈ H.map (DiagonalSignGroup).subtype := by
    refine ⟨pairDiagonalSigns i j, ?_, rfl⟩
    by_cases hij : i = j
    · subst j; rw [pairDiagonalSigns_same]; exact H.one_mem
    · exact h i j hij
  have hsingle {dec : DecidableEq J} (i : J) (z : ℤˣ) :
      @Pi.mulSingle J (fun _ ↦ ℤˣ) (fun _ ↦ inferInstance) dec i z =
        @Pi.mulSingle J (fun _ ↦ ℤˣ) (fun _ ↦ inferInstance)
          (fun a b ↦ Classical.propDecidable (a = b)) i z :=
    congrArg (fun d : DecidableEq J ↦ @Pi.mulSingle J (fun _ ↦ ℤˣ)
      (fun _ ↦ inferInstance) d i z) (Subsingleton.elim _ _)
  obtain ⟨x, hx, he⟩ := mem_of_prod_eq_one_of_pairFlips (H.map (DiagonalSignGroup).subtype)
    (by simpa only [hsingle] using hf) d.val d.property
  exact (Subtype.val_injective he) ▸ hx

/-- Projection of a half rotation is exactly the corresponding pair
of diagonal sign changes. -/
theorem typeA_halfRotation_eq_pairDiagonalSigns (e : PlaneEquiv) : typeACompactPlaneRotation e Real.pi =
      diagonalSignsToSpecialOrthogonal (pairDiagonalSigns (e (.inl 0)) (e (.inl 1))) := by
  apply Subtype.ext; rw [typeACompactPlaneRotation_matrix_add]
  change _ = Matrix.diagonal (fun i ↦
    (((pairDiagonalSigns (e (.inl 0)) (e (.inl 1))).val i : ℤ) : ℝ))
  have hab : e (.inl 0) ≠ e (.inl 1) := e.injective.ne
    (fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj h))
  ext i j
  by_cases hij : i = j <;> by_cases hi : i = e (.inl 0) <;>
    by_cases hj : i = e (.inl 1) <;>
    simp_all [pairDiagonalSigns, Pi.mulSingle_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Matrix.one_apply, eq_comm] <;> norm_num

variable [T2Space L] [ConnectedSpace L]

local notation "M" => C.preimage D
local notation "cM" => preimageCover C D
local notation "γ" => typeACoveredCompactPlaneRotation C hp

/-- The normalized half rotations generate the covered finite Cartan
if their coordinate planes represent every ordered pair of distinct
coordinates. -/
theorem typeA_covered_halfRotations_generate {I : Type*} (e : I → PlaneEquiv)
    (hI : ∀ i j : J, i ≠ j → ∃ α, e α (.inl 0) = i ∧ e α (.inl 1) = j)
    (m : I → M) (hm : ∀ α, (m α : L) = γ (e α) Real.pi)
    (hfull : ∀ α, γ (e α) (2 * Real.pi) = C.z)
    (hn : 1 ≤ n) :
    Subgroup.closure (Set.range m) = ⊤ := by
  classical
  let H := Subgroup.closure (Set.range m)
  let f : DiagonalSignGroup →* D := (diagonalSignsToSpecialOrthogonal (ι := J)).rangeRestrict
  have hproj (α : I) : (cM).proj (m α) = f (pairDiagonalSigns (e α (.inl 0)) (e α (.inl 1))) := by
    apply Subtype.ext; change C.proj (m α : L) = _
    rw [hm, typeACoveredCompactPlaneRotation_proj C hp (e α) Real.pi]
    exact typeA_halfRotation_eq_pairDiagonalSigns (e α)
  have hmap : H.map (cM).proj = ⊤ := by
    have he : (H.map (cM).proj).comap f = ⊤ := by
      apply typeA_pairDiagonalSigns_generate; intro i j hij
      obtain ⟨α, hα₀, hα₁⟩ := hI i j hij
      change f (pairDiagonalSigns i j) ∈ H.map (cM).proj
      exact ⟨m α, Subgroup.subset_closure ⟨α, rfl⟩, by rw [hproj, hα₀, hα₁]⟩
    exact Subgroup.comap_injective
      (diagonalSignsToSpecialOrthogonal (ι := J)).rangeRestrict_surjective (by simpa using he)
  have hz : (cM).z ∈ H := by
    let i : J := ⟨0, by omega⟩
    let j : J := ⟨1, by omega⟩
    have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; exact Nat.zero_ne_one hv
    obtain ⟨α, _, _⟩ := hI i j hij
    have he : (m α) ^ 2 = (cM).z := by
      apply Subtype.ext; change (m α : L) ^ 2 = C.z
      rw [hm, pow_two, ← typeACoveredCompactPlaneRotation_add C hp (e α) Real.pi Real.pi, ← two_mul,
        hfull]
    exact he ▸ H.pow_mem (Subgroup.subset_closure ⟨α, rfl⟩) 2
  have hker : (cM).proj.ker ≤ H := fun x hx ↦
    (((cM).kernel_iff x).mp hx).elim (fun h ↦ h.symm ▸ H.one_mem) (fun h ↦ h.symm ▸ hz)
  simpa only [hmap, Subgroup.comap_top] using (Subgroup.comap_map_eq_self hker).symm

end Endpoints

section ConnectedCover

open LieGroups
open scoped SpecialLinearCofactor

variable [T2Space L] [ConnectedSpace L]

local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "𝔨" => GroupLieAlgebra Iₒ SO
local notation "𝔩" => GroupLieAlgebra Iₒ L

/-- The kernel of a connected cover of the special orthogonal group
lies in the subgroup generated by the lifted consecutive plane
rotations, provided those rotations are periodic. -/
theorem specialOrthogonal_cover_ker_le_consecutive_rotations
    (q : L →* SO) (hq : IsCoveringMap (q : L → SO)) (hqs : Function.Surjective q)
    (e : P → PlaneEquiv)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (γ : P → ContinuousMap ℝ L) (h0 : ∀ i, γ i 0 = 1)
    (hadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hproj : ∀ i t, q (γ i t) = typeACompactPlaneRotation (e i) t)
    (hper : ∀ i, γ i (4 * Real.pi) = 1) :
    q.ker ≤ Subgroup.closure (Set.range fun z : P × ℝ ↦ γ z.1 z.2) := by
  classical
  letI : ChartedSpace ↥S L := localHomeomorphPullbackChartedSpace hq.isLocalHomeomorph
  letI : LieGroup Iₒ ∞ L := localHomeomorphPullback_lieGroup q hq.isLocalHomeomorph
  have hγ (i : P) : ContMDiff 𝓘(ℝ, ℝ) Iₒ ∞ (γ i) := by
    apply (contMDiff_into_pullback (V := ↥S) hq.isLocalHomeomorph).mpr
    refine ⟨(γ i).continuous, ?_⟩
    rw [show (q : L → SO) ∘ γ i = typeACompactPlaneRotation (e i) from funext (hproj i)]
    exact contMDiff_typeACompactPlaneRotation_cayley (e i)
  let Z (i : P) := rootCompactGenerator (I := Iₒ) (γ i) (h0 i)
  have hloc : IsLocalDiffeomorph Iₒ Iₒ ∞ (q : L → SO) :=
    localHomeomorphPullback_isLocalDiffeomorph hq.isLocalHomeomorph
  obtain ⟨d, _, hd, _, _⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph Iₒ Iₒ q hloc
  obtain ⟨D, hD⟩ := exists_specialOrthogonalCayleyLieEquiv_so («J» := J)
  let F := (LieAlgebra.Orthogonal.so J ℝ).incl.comp D.toLieHom
  have hF (X : 𝔨) : F X = (D X : Mat) := rfl
  have hFi : Function.Injective F := fun X Y h ↦
    D.injective (Subtype.ext h)
  let j : J := 0
  let SL := Matrix.SpecialLinearGroup J ℝ
  let ES := ↥(specialLinearCofactorSpace j)
  let IS := 𝓘(ℝ, ES)
  letI : FiniteDimensional ℝ (GroupLieAlgebra IS SL) := inferInstanceAs (FiniteDimensional ℝ ES)
  obtain ⟨dSL, hdSL⟩ := exists_specialLinearCofactorLieEquiv_sl j
  letI : IsKilling ℝ (SpecialLinear.sl J ℝ) := isKilling_typeASpecialLinear
  letI : IsKilling ℝ (GroupLieAlgebra IS SL) := dSL.symm.isKilling
  let θ := typeAInverseTranspose («J» := J)
  let Δ := mulAutDifferential θ (contMDiff_typeAInverseTranspose j)
    (contMDiff_typeAInverseTranspose_symm j)
  let f := specialOrthogonalToSpecialLinear J
  have hf : ContMDiff Iₒ IS ∞ f := contMDiff_specialOrthogonalToSpecialLinear_cofactor j
  letI : Finite f.ker := by
    rw [f.ker_eq_bot_iff.mpr (fun x y h ↦ Subtype.ext
      (congrArg (fun g : SL ↦ g.val) h))]
    infer_instance
  have hθf : θ.toMonoidHom.comp f = f := MonoidHom.ext fun g ↦
    (typeAInverseTranspose_fixed_iff (f g)).mpr g.property
  have hfix (X : 𝔨) : Δ (homLieDifferential (I := Iₒ) («J» := IS) f X) =
      homLieDifferential (I := Iₒ) («J» := IS) f X := by
    have H := homLieDifferential_comp f θ.toMonoidHom hf (contMDiff_typeAInverseTranspose j)
    rw [hθf] at H
    exact (DFunLike.congr_fun H X).symm
  have hz (i : P) : F (d (Z i)) = typeAConsecutivePlaneGenerator i := by
    rw [hF, hd, ← rootCompactGenerator_comp_monoidHom q hloc.contMDiff (γ i) (hγ i) (h0 i)]
    simpa only [rootCompactGenerator_eq_mfderiv,
      show (q : L → SO) ∘ γ i = typeACompactPlaneRotation (e i) from funext (hproj i),
      he₀, he₁, typeAConsecutivePlaneGenerator, typeAConsecutivePlaneEmbedding] using
      specialOrthogonalCayleyLieEquiv_so_plane D hD (e i)
  have hcent (X : 𝔨) : (∀ i ∈ (Finset.univ : Finset P), ⁅d (Z i), X⁆ = 0) ↔
        X ∈ Submodule.span ℝ ((fun i ↦ d (Z i)) '' (↑(Finset.univ : Finset P) : Set P)) := by
    rw [Finset.coe_univ, Set.image_univ,
      ← Submodule.apply_mem_span_image_iff_mem_span (f := F.toLinearMap) hFi,
      ← Set.range_comp]
    simp only [Function.comp_def, LieHom.coe_toLinearMap, hz]
    rw [← typeAConsecutivePlaneGenerator_selfCentralizing (F X)
      (by rw [hF]; exact (LieAlgebra.Orthogonal.mem_so J ℝ _).mp (D X).property)]
    simp only [Finset.mem_univ, true_implies, ← hFi.eq_iff, F.map_lie, map_zero, hz,
      Ring.lie_def, sub_eq_zero, commute_iff_eq]
    exact forall_congr' fun i ↦ eq_comm
  let ρSL := (Matrix.SpecialLinearGroup.toGL : SL →* Matˣ)
  have hρSL : ContMDiff IS Iₘ ∞ ρSL :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      (contMDiff_specialLinearCofactor_val j)
  have hiSL : Function.Injective ρSL := fun x y h ↦ Subtype.ext (congrArg Units.val h)
  have hΔ : IsCartanInvolution Δ := by
    have hmat := typeACofactorInverseTranspose_mfderiv_matrix j dSL hdSL
    have hpos := posDef_derived_cartanForm_of_faithful_matrix Δ
      ((SpecialLinear.sl J ℝ).incl.comp dSL.toLieHom)
      (Subtype.val_injective.comp dSL.injective) hmat
    letI : HasCentralRadical ℝ (GroupLieAlgebra IS SL) :=
      hasCentralRadical_of_posDef_derived_cartanForm Δ hpos
    exact isCartanInvolution_of_posDef_derived Δ
      (mfderiv_one_involutive θ (contMDiff_typeAInverseTranspose j) θ.left_inv) hpos
  letI : Finite ρSL.ker := by
    rw [ρSL.ker_eq_bot_iff.mpr hiSL]
    infer_instance
  apply ker_le_lifted_rotationSubgroup_of_cartan_fixed q hloc.contMDiff hq hqs
    (fun X Y h ↦ d.injective ((hd X).trans (h.trans (hd Y).symm)))
    f hf (injective_mfderiv_of_finite_ker f hf) Δ hΔ hfix
    ρSL hρSL (injective_mfderiv_of_finite_ker ρSL hρSL)
    (fun i t ↦ γ i t) hγ h0 hadd (4 * Real.pi) (by positivity) hper
  · intro i j hij s t
    rw [hproj, hproj]
    exact (typeA_consecutivePlaneRotations_properties e he₀ he₁).1 i j s t
  · intro X
    simpa only [← hd, Finset.mem_univ, true_implies, Finset.coe_univ, Set.image_univ] using hcent X

theorem specialOrthogonal_cover_ker_le_of_fullTurns
    (q : L →* SO) (hq : IsCoveringMap (q : L → SO)) (hqs : Function.Surjective q)
    (e : P → PlaneEquiv)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))
    (γ : P → ContinuousMap ℝ L) (h0 : ∀ i, γ i 0 = 1)
    (hadd : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hproj : ∀ i t, q (γ i t) = typeACompactPlaneRotation (e i) t)
    (hper : ∀ i, γ i (4 * Real.pi) = 1)
    (H : Subgroup L) (hH : ∀ i, γ i (2 * Real.pi) ∈ H) : q.ker ≤ H := by
  have hcomm : Pairwise fun i j ↦ ∀ s t : ℝ, Commute (γ i s) (γ j t) :=
    fun i j hij s ↦ commute_lifted_curve_of_covering q hq (γ j) (γ j).continuous
      (h0 j) (γ i s) (fun t ↦ by simpa only [hproj] using
        (typeA_consecutivePlaneRotations_properties e he₀ he₁).1 i j s t)
  intro x hx
  change q x = 1 at hx
  obtain ⟨F, hF, hprod⟩ := exists_rotationProductHom (fun i s ↦ γ i s) h0 hadd hcomm
  obtain ⟨u, hu⟩ := hF.symm ▸ (specialOrthogonal_cover_ker_le_consecutive_rotations
    q hq hqs e he₀ he₁ γ h0 hadd hproj hper hx)
  let t (i : P) : ℝ := (u i).toAdd
  have ht : ((Finset.univ : Finset P).toList.map (fun i ↦ γ i (t i))).prod = x :=
    (hprod u).symm.trans hu
  have hp : ((Finset.univ : Finset P).toList.map
      fun i ↦ typeACompactPlaneRotation (e i) (t i)).prod = 1 := by
    simpa only [map_list_prod, List.map_map, Function.comp_def, hproj, hx] using congrArg q ht
  have hm := (typeA_consecutivePlaneRotations_properties e he₀ he₁).2.1 t hp
  rw [← ht]
  apply H.list_prod_mem
  rintro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  obtain ⟨m, hm⟩ := hm i
  let f : Multiplicative ℝ →* L :=
    { toFun := fun v ↦ γ i v.toAdd, map_one' := h0 i,
      map_mul' := fun a b ↦ hadd i a.toAdd b.toAdd }
  have hh := map_zpow f (Multiplicative.ofAdd (2 * Real.pi)) m
  change γ i (m • (2 * Real.pi)) = (γ i (2 * Real.pi)) ^ m at hh
  rw [zsmul_eq_mul, hm] at hh
  rw [hh]
  exact H.zpow_mem (hH i) m

private theorem exists_conjugates_typeA_plane_rotations (e f : PlaneEquiv) : ∃ (g : SO) (ε : Bool), ∀ t : ℝ,
      g * typeACompactPlaneRotation e t * g⁻¹ =
        typeACompactPlaneRotation f (if ε then t else -t) := by
  obtain ⟨g, u, hu, hg⟩ := exists_typeACompactPlaneRotation_conjugate e f
  rcases hu with rfl | rfl
  · exact ⟨g, true, fun t ↦ by simpa using (hg t).symm⟩
  · exact ⟨g, false, fun t ↦ by simpa using (hg (-t)).symm⟩

private theorem exists_specialOrthogonal_conjugates_reverse_rotation (hn : 2 ≤ n) (e : PlaneEquiv) :
    ∃ g : SO, ∀ t, g * typeACompactPlaneRotation e t * g⁻¹ = typeACompactPlaneRotation e (-t) := by
  let j : Fin (Fintype.card J - 2) := ⟨0, by simp; omega⟩
  let a := e (.inl 0)
  let b := e (.inl 1)
  let c := e (.inr j)
  have hab : a ≠ b := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (e.injective h))
  have hca : c ≠ a := e.injective.ne (by simp)
  have hcb : c ≠ b := e.injective.ne (by simp)
  let d := pairDiagonalSigns a c
  have hd : d.val a ≠ d.val b := by
    change Pi.mulSingle (M := fun _ : J ↦ ℤˣ) a (-1) a *
      Pi.mulSingle (M := fun _ : J ↦ ℤˣ) c (-1) a ≠
      Pi.mulSingle (M := fun _ : J ↦ ℤˣ) a (-1) b *
      Pi.mulSingle (M := fun _ : J ↦ ℤˣ) c (-1) b
    simp [Pi.mulSingle_apply, hab, hab.symm, hca, hca.symm, hcb, hcb.symm]
  refine ⟨diagonalSignsToSpecialOrthogonal d, fun t ↦ ?_⟩
  apply mul_inv_eq_iff_eq_mul.mpr
  have h := typeA_planeRotation_mul_signs e d t
  change diagonalSignsToSpecialOrthogonal d * typeACompactPlaneRotation e t =
    typeACompactPlaneRotation e (if d.val a = d.val b then t else -t) *
      diagonalSignsToSpecialOrthogonal d at h
  rw [if_neg hd] at h; exact h

/-- For a connected covering homomorphism of the real special
orthogonal group in dimension at least three, its kernel has at
most two elements. A full turn in any coordinate plane generates it. -/
theorem exists_ker_specialOrthogonal_cover_eq_one_or_fullTurn
    (hn : 2 ≤ n) (q : L →* SO) (hq : IsCoveringMap (q : L → SO))
    (hqs : Function.Surjective q) :
    ∃ z : L, q z = 1 ∧ z * z = 1 ∧ ∀ x : L, q x = 1 → x = 1 ∨ x = z := by
  classical
  choose e he₀ he₁ using fun i : P ↦ exists_typeA_planeIndexEquiv _ _ (endpoints_distinct i)
  choose γ h₀ hproj hadd using fun i : P ↦ (exists_typeA_compact_plane_rotation_lift q hq (e i)).exists
  have hp (i : P) (t : ℝ) : q (γ i t) = typeACompactPlaneRotation (e i) t := congrFun (hproj i) t
  let T : ℝ := 2 * Real.pi
  have hfull (i : P) : q (γ i T) = 1 := (hp i T).trans (typeACompactPlaneRotation_two_pi (e i))
  have hcentral (i : P) : γ i T ∈ Subgroup.center L :=
    LieGroups.ker_le_center_of_isCoveringMap q hq (hfull i)
  have hconj (i j : P) (g : SO) (ε : Bool) (hg : ∀ t, g * typeACompactPlaneRotation (e i) t * g⁻¹ =
        typeACompactPlaneRotation (e j) (if ε then t else -t)) :
      γ i T = γ j (if ε then T else -T) := by
    obtain ⟨l, hl⟩ := hqs g
    have h := conjugate_lifted_plane_rotations_of_covering q hq (γ i) (γ j)
      (γ i).continuous (γ j).continuous (h₀ i) (h₀ j) l ε
      (fun t ↦ by simpa only [hp, hl] using hg t) T
    rw [Subgroup.mem_center_iff.mp (hcentral i) l, mul_inv_cancel_right] at h; exact h
  have hrev (i : P) : γ i (-T) = γ i T := by
    obtain ⟨g, hg⟩ := exists_specialOrthogonal_conjugates_reverse_rotation hn (e i)
    exact (hconj i i g false hg).symm
  have hsq (i : P) : γ i T * γ i T = 1 := by
    simpa only [add_neg_cancel, h₀, hrev] using (hadd i T (-T)).symm
  have hper (i : P) : γ i (4 * Real.pi) = 1 := by
    rw [show 4 * Real.pi = T + T by dsimp [T]; ring, hadd, hsq]
  let i₀ : P := ⟨0, by omega⟩
  let z := γ i₀ T
  have hsame (i : P) : γ i T = z := by
    obtain ⟨g, ε, hg⟩ := exists_conjugates_typeA_plane_rotations (e i) (e i₀)
    have h := hconj i i₀ g ε hg
    cases ε <;> simpa only [Bool.false_eq_true, if_false, if_true, hrev] using h
  refine ⟨z, hfull i₀, hsq i₀, fun x hx ↦
    eq_one_or_eq_of_mem_zpowers_of_sq_eq_one
      (by simpa only [pow_two] using hsq i₀) ?_⟩
  exact specialOrthogonal_cover_ker_le_of_fullTurns q hq hqs e he₀ he₁ γ h₀ hadd hp hper
    (Subgroup.zpowers z) (fun i ↦ ⟨1, by simpa only [zpow_one] using (hsame i).symm⟩) hx

/-- Every full coordinate-plane rotation in the connected compact
double cover ends at the covering involution. -/
theorem typeACoveredCompactPlaneRotation_two_pi_eq_z (f : PlaneEquiv) :
    typeACoveredCompactPlaneRotation C hp f (2 * Real.pi) = C.z := by
  classical
  choose e he₀ he₁ using fun i : P ↦ exists_typeA_planeIndexEquiv _ _ (endpoints_distinct i)
  have hi : ∃ i : P, typeACoveredCompactPlaneRotation C hp (e i) (2 * Real.pi) = C.z := by
    by_contra! h
    have hfull (i : P) : typeACoveredCompactPlaneRotation C hp (e i) (2 * Real.pi) = 1 :=
      ((C.kernel_iff _).mp ((typeACoveredCompactPlaneRotation_proj C hp (e i) _).trans
        (typeACompactPlaneRotation_two_pi (e i)))).resolve_right (h i)
    have hk := specialOrthogonal_cover_ker_le_of_fullTurns C.proj hp C.surjective
      e he₀ he₁ (fun i ↦ typeACoveredCompactPlaneRotation C hp (e i))
      (fun i ↦ typeACoveredCompactPlaneRotation_zero C hp (e i))
      (fun i ↦ typeACoveredCompactPlaneRotation_add C hp (e i))
      (fun i ↦ typeACoveredCompactPlaneRotation_proj C hp (e i))
      (fun i ↦ typeACoveredCompactPlaneRotation_four_pi C hp (e i)) (⊥) hfull
    exact C.z_ne_one (hk C.proj_z)
  obtain ⟨i, hi⟩ := hi
  obtain ⟨g, ε, hg⟩ := exists_conjugates_typeA_plane_rotations (e i) f
  obtain ⟨l, hl⟩ := C.surjective g
  let γ := typeACoveredCompactPlaneRotation C hp (e i)
  let η := typeACoveredCompactPlaneRotation C hp f
  have h : l * γ (2 * Real.pi) * l⁻¹ = η (if ε then 2 * Real.pi else -(2 * Real.pi)) :=
    conjugate_lifted_plane_rotations_of_covering C.proj hp γ η γ.continuous η.continuous
      (typeACoveredCompactPlaneRotation_zero C hp (e i))
      (typeACoveredCompactPlaneRotation_zero C hp f) l ε
      (fun t ↦ by simpa only [γ, η, typeACoveredCompactPlaneRotation_proj, hl] using hg t) _
  have hz : η (if ε then 2 * Real.pi else -(2 * Real.pi)) = C.z := by
    rw [← h]; change l * γ (2 * Real.pi) * l⁻¹ = C.z
    rw [show γ (2 * Real.pi) = C.z from hi, ← C.z_central l, mul_inv_cancel_right]
  cases ε
  · change η (-(2 * Real.pi)) = C.z at hz
    have h₁ : η (2 * Real.pi) * C.z = 1 := by
      rw [← hz]; change η (2 * Real.pi) * η (-(2 * Real.pi)) = 1
      rw [← typeACoveredCompactPlaneRotation_add C hp f, add_neg_cancel]
      exact typeACoveredCompactPlaneRotation_zero C hp f
    exact mul_right_cancel (h₁.trans C.z_mul_z.symm)
  · exact hz

section SpinSigns

variable {F : Type*} [AddCommGroup F] [Module ℂ F]
variable (e : Fin ((n + 1) / 2) →
  (Fin 2 ⊕ Fin (Fintype.card (Fin (n + 1)) - 2)) ≃ Fin (n + 1))
variable (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
variable (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true))

local notation "γ" => typeACoveredCompactPlaneRotation C hp

private def complexUnitSign : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)

private theorem complexUnitSign_injective : Function.Injective complexUnitSign :=
  Int.cast_injective.comp Units.val_injective

/-- The signs required on the spin factor for the degree-$k$ highest
weight are the reversals of the first $k$ signs, with the additional
prescribed sign in the last place. -/
theorem typeA_prod_spin_signs_for_petite_weight {r k : ℕ} (hr : 0 < r) (hk : k ≤ r)
    (negativeLast : Bool) :
    (∏ i : Fin r, if (i.val < k) ≠ (negativeLast = true ∧ i.val + 1 = r) then
      (-1 : ℂ) else 1) = (-1 : ℂ) ^ k * (if negativeLast then -1 else 1) := by
  classical
  let a (i : Fin r) := if i.val < k then (-1 : ℂ) else 1
  let b (i : Fin r) := if negativeLast = true ∧ i.val + 1 = r then (-1 : ℂ) else 1
  have hprod : (∏ i : Fin r, if (i.val < k) ≠ (negativeLast = true ∧ i.val + 1 = r) then
      (-1 : ℂ) else 1) = (∏ i, a i) * ∏ i, b i := by
    rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _
    by_cases h₁ : i.val < k <;> by_cases h₂ : negativeLast = true ∧ i.val + 1 = r <;>
      norm_num [a, b, h₁, h₂]
  have ha : (∏ i, a i) = (-1 : ℂ) ^ k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Fin.prod_univ_add]; simp [a]
  rw [hprod, ha]; congr 1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  cases negativeLast
  · simp [b]
  · rw [Fin.prod_univ_castSucc]
    have hlast (i : Fin r) : i.val + 1 ≠ r + 1 := by omega
    have hne (i : Fin r) : i.val ≠ r := Nat.ne_of_lt i.isLt
    simp [b, hlast, hne]

include he₀ he₁ in
private theorem typeA_exists_diagonal_reversal (s : P → ℤˣ) (hs : Even (n + 1) → ∏ i, s i = 1) :
    ∃ d : determinantOneDiagonalSigns J,
      ∀ i, d.val (e i (.inl 0)) = 1 ∧ d.val (e i (.inl 1)) = s i := by
  simp only [he₀, he₁]
  change ∃ d : determinantOneDiagonalSigns J,
    ∀ i, d.val (typeAConsecutivePairIndex i).castSucc = 1 ∧
      d.val (typeAConsecutivePairIndex i).succ = s i
  by_cases h : Even (n + 1)
  · obtain ⟨f, hf₀, hf₁⟩ := exists_typeAEvenPairingEquiv n (by
      obtain ⟨m, hm⟩ := h
      omega)
    let a : P ⊕ P → ℤˣ := Sum.elim (fun _ ↦ 1) s
    refine ⟨⟨a ∘ f.symm, ?_⟩, fun i ↦ ?_⟩
    · change (∏ j, (a ∘ f.symm) j) = 1
      rw [show (∏ j, (a ∘ f.symm) j) = ∏ j, a j from
        Equiv.prod_comp f.symm a, Fintype.prod_sum_type]
      simp [a, hs h]
    · rw [← hf₀ i, ← hf₁ i]; simp [a]
  · obtain ⟨f, hf₀, hf₁⟩ := exists_typeAOddPairingEquiv n (by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp h
      omega)
    let a : Unit ⊕ (P ⊕ P) → ℤˣ :=
      Sum.elim (fun _ ↦ (∏ i, s i)⁻¹) (Sum.elim (fun _ ↦ 1) s)
    refine ⟨⟨a ∘ f.symm, ?_⟩, fun i ↦ ?_⟩
    · change (∏ j, (a ∘ f.symm) j) = 1
      rw [show (∏ j, (a ∘ f.symm) j) = ∏ j, a j from
        Equiv.prod_comp f.symm a, Fintype.prod_sum_type]
      simp [a, Fintype.prod_sum_type]
    · rw [← hf₀ i, ← hf₁ i]; simp [a]

include he₀ he₁ in
/-- The level one-half factor contains the required simultaneous endpoint
signs. In even dimension the scalar on the product of the half rotations
fixes the product of the joint signs. -/
theorem exists_typeA_spin_signs_on_covered_planes [Nontrivial F]
    (hfull : ∀ f : PlaneEquiv, γ f (2 * Real.pi) = C.z)
    (hn : 1 ≤ n) (μ₀ : Representation ℂ L F) (hg : C.IsGenuine μ₀)
    (b : TypeASpinLabel n)
    (hc : Even (n + 1) → ∀ v : F,
      μ₀ ((Finset.univ : Finset P).toList.map (fun i ↦ γ (e i) Real.pi)).prod v =
        ((-Complex.I) ^ ((n + 1) / 2) * (if b.val then -1 else 1)) • v)
    (k : ℕ) (hk : k ≤ (n + 1) / 2) :
    let negativeLast := if Even (n + 1) then Bool.xor (decide (Odd k)) b.val else false
    ∃ v : F, v ≠ 0 ∧ ∀ i : P, (Complex.I • μ₀ (γ (e i) Real.pi)) v =
      (if (i.val < k) ≠ (negativeLast = true ∧ i.val + 1 = (n + 1) / 2)
        then (-1 : ℂ) else 1) • v := by
  classical
  intro negativeLast
  let A (i : P) : Module.End ℂ F := Complex.I • μ₀ (γ (e i) Real.pi)
  have hg' (i : P) : μ₀ (γ (e i) (2 * Real.pi)) = -1 := by
    rw [hfull]
    exact LinearMap.ext (fun v ↦ hg v)
  have hA (i : P) : A i * A i = 1 := by
    dsimp only [A]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Complex.I_mul_I,
      ← map_mul, ← typeACoveredCompactPlaneRotation_add C hp (e i) Real.pi Real.pi, ← two_mul, hg',
      neg_one_smul, neg_neg]
  have hcomm (i j : P) : Commute (A i) (A j) := by
    exact ((typeA_covered_consecutive_halfRotations_commute C hp e he₀ he₁ i j).map μ₀)
      |>.smul_left Complex.I |>.smul_right Complex.I
  have hreverse (s : P → ℤˣ)
      (htotal : Even (n + 1) → ∏ i, s i = 1) :
      ∃ T : F ≃ₗ[ℂ] F, ∀ i v, A i (T v) = complexUnitSign (s i) • T (A i v) := by
    obtain ⟨d, hd⟩ := typeA_exists_diagonal_reversal e he₀ he₁ s htotal
    obtain ⟨g, hg⟩ := C.surjective (diagonalSignsToSpecialOrthogonal d)
    refine ⟨LinearMap.GeneralLinearGroup.toLinearEquiv (μ₀.asGroupHom g), fun i v ↦ ?_⟩
    let ε := decide (s i = 1)
    have hε : (d.val (e i (.inl 0)) = d.val (e i (.inl 1))) ↔ s i = 1 := by
      rw [(hd i).1, (hd i).2]
      exact eq_comm
    have hproj (x : ℝ) : C.proj g * C.proj (γ (e i) x) * (C.proj g)⁻¹ =
        C.proj (γ (e i) (if ε then x else -x)) := by
      simp only [hg, typeACoveredCompactPlaneRotation_proj C hp]; apply mul_inv_eq_iff_eq_mul.mpr
      simpa only [hε, ε, decide_eq_true_eq] using typeA_planeRotation_mul_signs (e i) d x
    have hconj := conjugate_lifted_plane_rotations_of_covering C.proj hp (γ (e i)) (γ (e i))
        (γ (e i)).continuous (γ (e i)).continuous
        (typeACoveredCompactPlaneRotation_zero C hp (e i))
        (typeACoveredCompactPlaneRotation_zero C hp (e i)) g ε hproj
    have hn : μ₀ (γ (e i) (-Real.pi)) = -μ₀ (γ (e i) Real.pi) := by
      have h := congrArg μ₀ (typeACoveredCompactPlaneRotation_add C hp (e i)
        (2 * Real.pi) (-Real.pi))
      rw [show 2 * Real.pi + -Real.pi = Real.pi by ring, map_mul, hg' i, neg_one_mul] at h
      simpa only [neg_neg] using (congrArg Neg.neg h).symm
    have hc := congrArg μ₀ ((mul_inv_eq_iff_eq_mul).mp (hconj Real.pi))
    simp only [map_mul] at hc
    change Complex.I • μ₀ (γ (e i) Real.pi) (μ₀ g v) =
      complexUnitSign (s i) • μ₀ g (Complex.I • μ₀ (γ (e i) Real.pi) v)
    rw [map_smul]
    have he := congrArg (fun B : Module.End ℂ F ↦ Complex.I • B v) hc
    have hone : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (s i) with h | h
    · simpa [ε, h, complexUnitSign, Module.End.mul_apply] using he.symm
    · simpa [ε, h, complexUnitSign, hn, neg_mul, Module.End.mul_apply, smul_neg, hone] using
        (congrArg Neg.neg he).symm

  have hparity (hEven : Even (n + 1)) :
      (-1 : ℂ) ^ k * (if negativeLast then -1 else 1) = (if b.val then -1 else 1) := by
    by_cases hK : Odd k <;> cases hb : b.val <;>
      simp [negativeLast, hEven, neg_one_pow_eq_ite, ← Nat.not_odd_iff_even, hK, hb]
  have hcentral (hEven : Even (n + 1)) (η : P → ℂ) (v : F) (hv : v ≠ 0)
      (hη : ∀ i, A i v = η i • v) : ∏ i, η i = (if b.val then -1 else 1) := by
    have hη' (i : P) : μ₀ (γ (e i) Real.pi) v = (-Complex.I * η i) • v := by
      have h := congrArg (fun x : F ↦ -Complex.I • x) (hη i)
      simpa only [A, LinearMap.smul_apply, smul_smul, neg_mul, Complex.I_mul_I,
        neg_neg, one_smul] using h
    have h := representation_listProduct_apply_of_eigenvector μ₀
      (fun i ↦ γ (e i) Real.pi) (fun i ↦ -Complex.I * η i) v hη' Finset.univ.toList
    simp only [List.prod_map_mul, Finset.prod_map_toList, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at h
    rw [hc hEven] at h
    exact (mul_right_inj' (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))).mp
      ((smul_left_injective ℂ hv h).symm)

  let s (i : P) : ℤˣ :=
    if (i.val < k) ≠ (negativeLast = true ∧ i.val + 1 = (n + 1) / 2) then -1 else 1
  obtain ⟨x, hx, hsign⟩ :=
    exists_common_sign_eigenvector_on_finset A hA hcomm Finset.univ
  let η (i : P) : ℤˣ := if A i x = x then 1 else -1
  have hη (i : P) : A i x = complexUnitSign (η i) • x := by
    by_cases hi : A i x = x
    · simp [η, hi, complexUnitSign]
    · simpa [η, hi, complexUnitSign] using (hsign i (Finset.mem_univ _)).resolve_left hi
  have hprod (he : Even (n + 1)) : (∏ i, η i) = ∏ i, s i := by
    apply complexUnitSign_injective
    rw [map_prod, map_prod, hcentral he (fun i ↦ complexUnitSign (η i)) x hx hη]
    simpa [s, complexUnitSign, apply_ite] using
      ((typeA_prod_spin_signs_for_petite_weight (by omega) hk negativeLast).trans (hparity he)).symm
  let t (i : P) := s i * η i
  have htp (he : Even (n + 1)) : ∏ i, t i = 1 := by
    rw [show (∏ i, t i) = (∏ i, s i) * ∏ i, η i from Finset.prod_mul_distrib,
      ← hprod he, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ Int.units_mul_self (η i)
  obtain ⟨T, hT⟩ := hreverse t htp
  refine ⟨T x, fun h ↦ hx (T.injective (by simpa using h)), fun i ↦ ?_⟩
  have hfinal : A i (T x) = complexUnitSign (s i) • T x := by
    rw [hT i x, hη i, map_smul, smul_smul, ← map_mul]
    simp only [t, mul_assoc, Int.units_mul_self, mul_one]
  simpa [A, s, complexUnitSign, apply_ite] using hfinal

end SpinSigns



end ConnectedCover

end Langlands.RealCoveringGroups
