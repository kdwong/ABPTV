import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteCompactCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import Mathlib.Topology.Homotopy.Lifting

/-! # Based lifts of the compact coordinate-plane rotations -/

noncomputable section

open Matrix LieAlgebra
open scoped ContDiff Manifold LieGroup Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)

/-- The charted space on the compact covering group is pulled back
from the Cayley atlas of its special orthogonal quotient. -/
@[instance_reducible]
def typeACoveredCompactChartedSpace (C : RealCoveringGroup.AlgebraicDoubleCover SO L)
    (hp : IsCoveringMap (C.proj : L → SO)) : ChartedSpace ↥S L :=
  localHomeomorphPullbackChartedSpace (f := (C.proj : L → SO)) hp.isLocalHomeomorph

/-- The continuous rotation lift based at the identity, for each
oriented coordinate plane in the special orthogonal quotient. -/
theorem exists_typeA_compact_plane_rotation_lift
    (C : RealCoveringGroup.AlgebraicDoubleCover SO L)
    (hp : IsCoveringMap (C.proj : L → SO)) (e : U) :
    ∃! γ : ContinuousMap ℝ L, γ 0 = 1 ∧
      (fun t : ℝ ↦ C.proj (γ t)) = (fun t : ℝ ↦ typeACompactPlaneRotation e t) := by
  let b : ContinuousMap ℝ SO :=
    ⟨typeACompactPlaneRotation e, (contMDiff_typeACompactPlaneRotation_cayley e).continuous⟩
  have hb : C.proj 1 = b 0 := by
    change C.proj 1 = typeACompactPlaneRotation e 0
    rw [map_one, typeACompactPlaneRotation_zero]
  exact hp.existsUnique_continuousMap_lifts b 0 1 hb

/-- The unique rotation in the compact cover with given projected
oriented plane rotation and identity initial point. -/
def typeACoveredCompactPlaneRotation (C : RealCoveringGroup.AlgebraicDoubleCover SO L)
    (hp : IsCoveringMap (C.proj : L → SO)) (e : U) : ContinuousMap ℝ L :=
  (exists_typeA_compact_plane_rotation_lift C hp e).choose

@[simp] theorem typeACoveredCompactPlaneRotation_zero
    (C : RealCoveringGroup.AlgebraicDoubleCover SO L)
    (hp : IsCoveringMap (C.proj : L → SO)) (e : U) :
    typeACoveredCompactPlaneRotation C hp e 0 = 1 :=
  (exists_typeA_compact_plane_rotation_lift C hp e).choose_spec.1.1

@[simp] theorem typeACoveredCompactPlaneRotation_proj
    (C : RealCoveringGroup.AlgebraicDoubleCover SO L)
    (hp : IsCoveringMap (C.proj : L → SO)) (e : U) (t : ℝ) :
    C.proj (typeACoveredCompactPlaneRotation C hp e t) = typeACompactPlaneRotation e t :=
  congrFun (exists_typeA_compact_plane_rotation_lift C hp e).choose_spec.1.2 t

variable (C : RealCoveringGroup.AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ)))

/-- The identity-based lift of the rotation is a one-parameter subgroup. -/
theorem typeACoveredCompactPlaneRotation_add (e : U) (s t : ℝ) :
    typeACoveredCompactPlaneRotation C hp e (s + t) =
      typeACoveredCompactPlaneRotation C hp e s * typeACoveredCompactPlaneRotation C hp e t := by
  let γ := typeACoveredCompactPlaneRotation C hp e
  let f (v : ℝ) := γ (s + v)
  let g (v : ℝ) := γ s * γ v
  have hf : Continuous f := γ.continuous.comp (continuous_const.add continuous_id)
  have hg : Continuous g := continuous_const.mul γ.continuous
  have he : (C.proj : L → SO) ∘ f = C.proj ∘ g := by
    funext v
    change C.proj (γ (s + v)) = C.proj (γ s * γ v)
    simp only [map_mul, γ, typeACoveredCompactPlaneRotation_proj, typeACompactPlaneRotation_add]
  have h0 : f 0 = g 0 := by simp [f, g, γ]
  exact congrFun (hp.eq_of_comp_eq hf hg he (0 : ℝ) h0) t

/-- Every lifted plane rotation has period four pi. -/
theorem typeACoveredCompactPlaneRotation_four_pi (e : U) :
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
    cases b <;> cases c <;> simp only [Bool.false_eq_true, if_false, if_true] at hval
    · change 2 * i.val = 2 * j.val at hval
      have hij : i = j := Fin.ext (by omega)
      subst j
      rfl
    · change 2 * i.val = 2 * j.val + 1 at hval
      omega
    · change 2 * i.val + 1 = 2 * j.val at hval
      omega
    · change 2 * i.val + 1 = 2 * j.val + 1 at hval
      have hij : i = j := Fin.ext (by omega)
      subst j
      rfl

/-- The pulled-back atlas makes the covered compact group a Lie group. -/
theorem typeACoveredCompactLieGroup
    (C : RealCoveringGroup.AlgebraicDoubleCover SO L)
    (hp : IsCoveringMap (C.proj : L → SO)) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    LieGroup Iₒ ∞ L :=
  localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph

/-- The lifted rotation is smooth for the pulled-back atlas. -/
theorem contMDiff_typeACoveredCompactPlaneRotation (e : U) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    ContMDiff 𝓘(ℝ, ℝ) Iₒ ∞ (typeACoveredCompactPlaneRotation C hp e) := by
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
  intro t
  apply (contMDiffAt_into_pullback (V := ↥S) hp.isLocalHomeomorph).mpr
  refine ⟨(typeACoveredCompactPlaneRotation C hp e).continuous.continuousAt, ?_⟩
  have he : (C.proj : L → SO) ∘ typeACoveredCompactPlaneRotation C hp e =
      typeACompactPlaneRotation e := funext (typeACoveredCompactPlaneRotation_proj C hp e)
  rw [he]
  exact (contMDiff_typeACompactPlaneRotation_cayley e).contMDiffAt

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The differential of the actual compact cover, followed by the
isotropic change of basis, gives the paired coordinates for consecutively
oriented lifted rotations. -/
theorem exists_typeACoveredCompact_paired_differential
    (e : P → U)
    (he₀ : ∀ i, e i (.inl 0) = typeAConsecutivePlaneEmbedding n (i, false))
    (he₁ : ∀ i, e i (.inl 1) = typeAConsecutivePlaneEmbedding n (i, true)) :
    letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
    letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
    ∃ (opp : J → J) (ho : Function.Involutive opp) (p : P ↪ J) (h : J → ℝ)
      (φ : (ℂ ⊗[ℝ] GroupLieAlgebra Iₒ L) ≃ₗ⁅ℂ⁆
        skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)),
      ((∃ x, opp x = x) → 2 * ((n + 1) / 2) + 1 = n + 1) ∧
      (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧
      (∀ i, 0 < h (p i)) ∧ (∀ x, 0 < h x → ∃ i, p i = x) ∧ StrictAnti (h ∘ p) ∧
      ∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₒ)
        (typeACoveredCompactPlaneRotation C hp (e i))
        (typeACoveredCompactPlaneRotation_zero C hp (e i))) =
        orthogonalPairingRootVector opp ho (p i) (p i) := by
  classical
  letI : ChartedSpace ↥S L := typeACoveredCompactChartedSpace C hp
  letI : LieGroup Iₒ ∞ L := typeACoveredCompactLieGroup C hp
  obtain ⟨opp, ho, p, h, F, _, hpair, hfix, hh, hi, hpos, hs, hanti, hF, _, _⟩ :=
    exists_typeA_consecutivePairing_height_comparison (n := n)
  letI : CompleteSpace ↥S := FiniteDimensional.complete ℝ ↥S
  have hloc : IsLocalDiffeomorph Iₒ Iₒ ∞ (C.proj : L → SO) :=
    localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph
  obtain ⟨d, dℂ, hd, _, hdℂ⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph Iₒ Iₒ C.proj hloc
  obtain ⟨D, hD⟩ := exists_specialOrthogonalCayleyComplexLieEquiv_so
    («J» := J) (β := Fin (Fintype.card J - 2))
  refine ⟨opp, ho, p, h, dℂ.trans (D.trans F),
    hfix, hh, hi, hpos, hs, hanti, fun i ↦ ?_⟩
  let γ := typeACoveredCompactPlaneRotation C hp (e i)
  have hγ₀ : γ 0 = 1 := typeACoveredCompactPlaneRotation_zero C hp (e i)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) Iₒ ∞ γ := contMDiff_typeACoveredCompactPlaneRotation C hp (e i)
  have heq : (C.proj : L → SO) ∘ γ = typeACompactPlaneRotation (e i) :=
    funext (typeACoveredCompactPlaneRotation_proj C hp (e i))
  have hroot : d (rootCompactGenerator (I := Iₒ) γ hγ₀) =
      rootCompactGenerator (I := Iₒ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i)) := by
    rw [hd, ← rootCompactGenerator_comp_monoidHom C.proj hloc.contMDiff γ hγ hγ₀]
    simp only [rootCompactGenerator_eq_mfderiv, heq]
  change F (D (dℂ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₒ) γ hγ₀))) = _
  rw [hdℂ, hroot]
  have heq' : D (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₒ)
      (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
      F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) := by
    apply Subtype.ext
    rw [hD, hF, he₀, he₁, (hpair i).1, (hpair i).2]
    rfl
  rw [heq', F.apply_symm_apply]

end Langlands.RealCoveringGroups
