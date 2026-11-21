import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticLiftedSignLattice
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticRootRotationRescaling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticStandardRootExponentials

/-!
# Lifted endpoints of the symplectic matrix root rotations

The endpoints for distinct symplectic pairs are quotients of coordinate
half-turns. For a single pair the endpoint is its coordinate half-turn or
its inverse.
-/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "SMat" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ
local notation "root" => symplecticMatrixRootVector

attribute [local instance] LieRing.ofAssociativeRing
local instance : CompleteSpace SMat := FiniteDimensional.complete ℝ _

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
  (hp : IsCoveringMap (C.proj : E → symplecticGroup ι ℝ))
  (L : Multiplicative (ι → ℝ) →* E)
  (hL : Continuous (fun t : ι → ℝ ↦ L (Multiplicative.ofAdd t)))
  (hLp : C.proj.comp L = symplecticCoordinateRotations)

local notation "u" i:arg => L (Multiplicative.ofAdd (Pi.single i Real.pi))

include hp hL hLp

set_option backward.isDefEq.respectTransparency false in
private theorem symplectic_lift_pi_eq_single_inv (i : ι)
    (ρ : ℝ → E) (hρ : Continuous ρ) (hρ₀ : ρ 0 = 1)
    (hρp : ∀ t : ℝ, (C.proj (ρ t) : SMat) = NormedSpace.exp
      (t • (root (.inl i) (.inr i) - root (.inr i) (.inl i)))) :
    ρ Real.pi = (u i)⁻¹ := by
  let angle (t : ℝ) : ι → ℝ := Pi.single i (-t)
  let η (t : ℝ) := L (Multiplicative.ofAdd (angle t))
  have hη : Continuous η := by
    apply hL.comp
    apply continuous_pi
    intro k
    by_cases hk : k = i
    · subst k
      simpa only [angle, Pi.single_eq_same] using continuous_neg
    · simp only [angle, Pi.single_eq_of_ne hk]
      exact continuous_const
  have he : ρ = η := by
    apply hp.eq_of_comp_eq hρ hη (a := (0 : ℝ))
    · funext t
      apply Subtype.ext
      change (C.proj (ρ t) : SMat) =
        (C.proj (L (Multiplicative.ofAdd (angle t))) : SMat)
      rw [hρp t, show C.proj (L (Multiplicative.ofAdd (angle t))) =
        symplecticCoordinateRotations (Multiplicative.ofAdd (angle t)) from
        DFunLike.congr_fun hLp _]
      exact (symplecticCoordinateRotation_single_eq_exp i t).symm
    · simp [hρ₀, η, angle]
  rw [he]
  change L (Multiplicative.ofAdd (angle Real.pi)) = (u i)⁻¹
  have hh : angle Real.pi = -(Pi.single i Real.pi : ι → ℝ) := by
    ext k
    by_cases hk : k = i <;> simp [angle, hk]
  rw [hh]
  exact map_inv L (Multiplicative.ofAdd (Pi.single i Real.pi))

set_option backward.isDefEq.respectTransparency false in
private theorem symplectic_standard_root_lift_endpoint
    (p q : ι ⊕ ι) (hpq : p ≠ q)
    (ρ : ℝ → E) (hρ : Continuous ρ) (hρ₀ : ρ 0 = 1)
    (hρneg : ∀ t : ℝ, ρ (-t) = (ρ t)⁻¹)
    (hρp : ∀ t : ℝ, (C.proj (ρ t) : SMat) =
      NormedSpace.exp (t • (root p q - root q p))) :
    let i := p.elim id id
    let j := q.elim id id
    if i = j then ρ Real.pi = u i ∨ ρ Real.pi = (u i)⁻¹
    else ρ Real.pi = u i * (u j)⁻¹ := by
  have hdiff (i j : ι) (hij : i ≠ j)
      (h : ∀ t : ℝ, (C.proj (ρ t) : SMat) =
        NormedSpace.exp (t • (root (.inl i) (.inl j) - root (.inl j) (.inl i)))) :
      ρ Real.pi = u i * (u j)⁻¹ := by
    let e := symplecticPairEquiv i j hij
    have he (t : ℝ) : C.proj (ρ t) = symplecticBlockInclusion e (symplecticPlaneRotation t) := by
      apply Subtype.ext
      rw [h t]
      simpa [e] using (symplecticPlaneRotation_eq_exp e t).symm
    simpa [e] using symplecticPlaneRotation_lift_pi_eq_coordinate_difference
      C hp e L hL hLp ρ hρ hρ₀ he
  have hplus (i j : ι) (hij : i ≠ j) (η : ℝ → E) (hη : Continuous η) (hη₀ : η 0 = 1)
      (h : ∀ t : ℝ, (C.proj (η t) : SMat) =
        NormedSpace.exp (t • (root (.inr i) (.inl j) - root (.inl j) (.inr i)))) :
      η Real.pi = u i * (u j)⁻¹ := by
    let e := symplecticPairEquiv i j hij
    have he (t : ℝ) :
        C.proj (η t) = symplecticBlockInclusion e (symplecticPlaneRotationPlus t) := by
      apply Subtype.ext
      rw [h t]
      simpa [e] using (symplecticPlaneRotationPlus_eq_exp e t).symm
    simpa [e] using symplecticPlaneRotationPlus_lift_pi_eq_coordinate_difference
      C hp e L hL hLp η hη hη₀ he
  have hrev (t : ℝ) : (C.proj (ρ (-t)) : SMat) =
      NormedSpace.exp (t • (root q p - root p q)) := by
    rw [hρp, neg_smul, ← smul_neg, neg_sub]
  have hρ' : Continuous (fun t : ℝ ↦ ρ (-t)) := hρ.comp continuous_neg
  have hρ'₀ : ρ (-0) = 1 := by simpa only [neg_zero] using hρ₀
  rcases p with i | i <;> rcases q with j | j
  · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inl h)
    simpa [hij] using hdiff i j hij hρp
  · by_cases hij : i = j
    · subst j
      simpa using Or.inr (a := ρ Real.pi = u i)
        (symplectic_lift_pi_eq_single_inv C hp L hL hLp i ρ hρ hρ₀ hρp)
    · have h := hplus j i (Ne.symm hij) _ hρ' hρ'₀ hrev
      change ρ (-Real.pi) = _ at h
      rw [hρneg] at h
      simpa [hij, _root_.mul_inv_rev] using congrArg Inv.inv h
  · by_cases hij : i = j
    · subst j
      have h := symplectic_lift_pi_eq_single_inv C hp L hL hLp i _ hρ' hρ'₀ hrev
      change ρ (-Real.pi) = _ at h
      rw [hρneg] at h
      simpa using Or.inl (b := ρ Real.pi = (u i)⁻¹) (inv_injective h)
    · simpa [hij] using hplus i j hij ρ hρ hρ₀ hρp
  · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inr h)
    have he (x y : ι) : root (.inr x) (.inr y) = -root (.inl y) (.inl x) := by
      ext (k | k) (l | l) <;> simp [symplecticMatrixRootVector]
    have h (t : ℝ) : (C.proj (ρ t) : SMat) =
        NormedSpace.exp (t • (root (.inl i) (.inl j) - root (.inl j) (.inl i))) := by
      rw [hρp, he i j, he j i, neg_sub_neg]
    simpa [hij] using hdiff i j hij h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- A lifted half-turn with reciprocally normalized root coefficients is a
coordinate half-turn or its inverse on a single pair. On distinct pairs it
is exactly the quotient of the two coordinate half-turns.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplectic_root_lift_endpoint_of_rescaled_generators
    (p q : ι ⊕ ι) (hpq : p ≠ q) (H : 𝔰𝔭) (hH : (H : SMat).IsDiag)
    (hX : ⁅(H : SMat), root p q⁆ = (2 : ℝ) • root p q)
    (hY : ⁅(H : SMat), root q p⁆ = (-2 : ℝ) • root q p)
    (c : ℝ) (hc : c ≠ 0) (γ : ℝ → E) (hγ : Continuous γ) (hγ₀ : γ 0 = 1)
    (hγp : ∀ t : ℝ, (C.proj (γ t) : SMat) =
      NormedSpace.exp (t • (c • root p q - c⁻¹ • root q p)))
    (hπ : (C.proj (γ Real.pi) : SMat).IsDiag) :
    let i := p.elim id id
    let j := q.elim id id
    if i = j then γ Real.pi = u i ∨ γ Real.pi = (u i)⁻¹
    else γ Real.pi = u i * (u j)⁻¹ := by
  let D : SMat := root p q - root q p
  have hD : D ∈ 𝔰𝔭 := LieSubalgebra.sub_mem _ (symplecticMatrixRootVector_mem p q)
    (symplecticMatrixRootVector_mem q p)
  obtain ⟨r, hr, hre⟩ := exists_symplectic_exponentialHom D hD
  let b : C(ℝ, symplecticGroup ι ℝ) := ⟨_, hr⟩
  obtain ⟨ρ, ⟨hρ₀, hρb⟩, _⟩ := hp.existsUnique_continuousMap_lifts b (0 : ℝ) (1 : E) (by
    change C.proj 1 = r 1
    rw [map_one, map_one])
  have hρr (t : ℝ) : C.proj (ρ t) = r (Multiplicative.ofAdd t) := congrFun hρb t
  have hρp (t : ℝ) : (C.proj (ρ t) : SMat) = NormedSpace.exp (t • D) := by
    rw [hρr, hre]
  have hρneg (t : ℝ) : ρ (-t) = (ρ t)⁻¹ := by
    have he : (fun t : ℝ ↦ ρ (-t)) = fun t : ℝ ↦ (ρ t)⁻¹ := by
      apply hp.eq_of_comp_eq (ρ.continuous.comp continuous_neg) ρ.continuous.inv (a := (0 : ℝ))
      · funext t
        change C.proj (ρ (-t)) = C.proj ((ρ t)⁻¹)
        rw [map_inv, hρr, hρr]
        exact map_inv r (Multiplicative.ofAdd t)
      · simp [hρ₀]
    exact congrFun he t
  have hstd := symplectic_standard_root_lift_endpoint C hp L hL hLp p q hpq
    ρ ρ.continuous hρ₀ hρneg hρp
  have hres := symplectic_lift_pi_eq_of_rescaled_root_exponentials C hp H (root p q) (root q p)
    hH hX hY c hc γ ρ hγ ρ.continuous hγ₀ hρ₀ hγp hρp hπ
  let i := p.elim id id
  let j := q.elim id id
  change (if i = j then γ Real.pi = u i ∨ γ Real.pi = (u i)⁻¹
    else γ Real.pi = u i * (u j)⁻¹)
  change (if i = j then ρ Real.pi = u i ∨ ρ Real.pi = (u i)⁻¹
    else ρ Real.pi = u i * (u j)⁻¹) at hstd
  by_cases hcpos : 0 < c
  · rw [if_pos hcpos, one_mul] at hres
    rwa [hres]
  · rw [if_neg hcpos, neg_one_mul, hρneg] at hres
    by_cases hij : i = j
    · rw [if_pos hij] at hstd ⊢
      rcases hstd with h | h
      · exact Or.inr (hres.trans (congrArg Inv.inv h))
      · exact Or.inl (hres.trans (by simpa only [inv_inv] using congrArg Inv.inv h))
    · rw [if_neg hij] at hstd ⊢
      rw [hres, hstd]
      have hcomm : Commute (u i) (u j) :=
        (Commute.all (Multiplicative.ofAdd (Pi.single i Real.pi))
          (Multiplicative.ofAdd (Pi.single j Real.pi))).map L
      have hangle (k : ι) :
          symplecticHalfTurnAngles (Multiplicative.ofAdd (Pi.single k (1 : ℤ))) =
            Multiplicative.ofAdd (Pi.single k Real.pi) := by
        apply Multiplicative.toAdd.injective
        funext a
        change ((Pi.single k 1 : ι → ℤ) a : ℝ) * Real.pi = (Pi.single k Real.pi : ι → ℝ) a
        by_cases ha : a = k <;> simp [ha]
      have hu : (u i) ^ 2 = (u j) ^ 2 := by
        simpa only [MonoidHom.comp_apply, hangle] using
          symplecticLiftedHalfTurn_sq_eq C hp L hL hLp i j
      have hs : (u i * (u j)⁻¹) ^ 2 = 1 := by
        rw [hcomm.inv_right.mul_pow, inv_pow, hu, mul_inv_cancel]
      exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hs)

end Langlands.RealCoveringGroups
